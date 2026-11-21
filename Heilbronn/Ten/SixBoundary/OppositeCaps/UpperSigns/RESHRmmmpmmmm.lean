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

/-! The scalar contradiction of the RE/SH route Rmmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,8) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) false] ++ base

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) false hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨3, .hull 5, .central false, .hull 2, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 2, false, true⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb20 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,8) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 3, .central false, .hull 2, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (1,[14, 127]), (-1,[17, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 3 4 5 6 8
def clause : Clause := [[(-1,[456, 38]), (-1,[568, 34]), (-1,[468, 35]), (1,[458, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [[(-1,[35, 268]), (-1,[356, 28]), (-1,[56, 238]), (1,[36, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 0 4 1 7
def clause : Clause := [[(-1,[14, 279]), (-1,[147, 29]), (-1,[17, 249]), (1,[47, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (-1,[568, 134]), (-1,[468, 135]), (1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (-1,[568, 347]), (-1,[468, 357]), (1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 5 2 1 7 9
def clause : Clause := [[(-1,[127, 459]), (-1,[179, 245]), (-1,[279, 145]), (1,[129, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 5 6 8
def clause : Clause := [[(1,[256, 148]), (-1,[568, 124]), (-1,[268, 145]), (-1,[258, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 6 8 9
def clause : Clause := [[(-1,[268, 149]), (-1,[689, 124]), (-1,[289, 146]), (1,[269, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(1,[356, 148]), (-1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (-1,[46, 258]), (1,[26, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 8 2 4 6 7
def clause : Clause := [[(-1,[246, 578]), (-1,[467, 258]), (1,[267, 458]), (-1,[247, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(-1,[34, 568]), (1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (-1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (1,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,8,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(1,[356, 48]), (-1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (1,[136, 258]), (-1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.supportPent (7,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.supportPent (1,2,3,8,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (4,5,8) 6
def clause : Clause := [[(1,[458]), (-1,[456]), (-1,[568]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 2 5 1 8
def clause : Clause := [[(-1,[125, 368]), (-1,[158, 236]), (-1,[128, 356]), (1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 4 5 1 9
def clause : Clause := [[(1,[145, 689]), (-1,[159, 468]), (-1,[149, 568]), (-1,[459, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,7,8)
def clause : Clause := [[(1,[347]), (-1,[378]), (1,[348]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (6,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def terms : SignedPoly := earSupportTerms (3,1,5,6,8) false (2199289/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨0,2,4,1,7⟩
def clause : Clause := [[(-1,[24, 17]), (-1,[12, 47]), (1,[27, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.supportPent (0,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.supportPent (6,3,2,7,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (1,[129, 379]), (-1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.supportPent (3,7,5,6,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(1,[356]), (1,[368]), (-1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.supportPent (1,3,8,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C149

namespace C150
def rel : Relation := Relation.supportPent (5,6,8,3,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C150

namespace C151
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨5,4,7,8,9⟩
def clause : Clause := [[(1,[457, 589]), (-1,[458, 579]), (-1,[459, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(-1,[234, 678]), (-1,[348, 267]), (1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.supportPent (3,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C159

namespace C160
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(-1,[35, 568]), (-1,[56, 358]), (1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 5 6 2 3 4 8
def clause : Clause := [[(-1,[234, 568]), (-1,[348, 256]), (1,[248, 356]), (-1,[238, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 5 8 2 4 1 6
def clause : Clause := [[(-1,[124, 568]), (-1,[146, 258]), (1,[126, 458]), (-1,[246, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 1 7 3 5 6 8
def clause : Clause := [[(1,[356, 178]), (-1,[568, 137]), (-1,[368, 157]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(1,[135, 679]), (-1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 7 9 3 1 6 8
def clause : Clause := [[(1,[136, 789]), (-1,[168, 379]), (-1,[368, 179]), (-1,[138, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(1,[126, 189]), (-1,[128, 169]), (-1,[129, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [[(1,[136, 189]), (-1,[138, 169]), (-1,[139, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [[(-1,[236, 568]), (-1,[256, 368]), (1,[268, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(1,[256, 168]), (-1,[126, 568]), (-1,[268, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨8,2,3,1,6⟩
def clause : Clause := [[(-1,[238, 168]), (-1,[128, 368]), (1,[268, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (1,[168, 245]), (-1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (1,[157, 29]), (-1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 4 6 2 3 1 8
def clause : Clause := [[(-1,[123, 468]), (-1,[138, 246]), (1,[128, 346]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(-1,[25, 168]), (-1,[258, 16]), (1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(-1,[35, 168]), (-1,[358, 16]), (1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(-1,[235, 168]), (-1,[358, 126]), (1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 1 8 3 5 7 9
def clause : Clause := [[(1,[357, 189]), (-1,[579, 138]), (-1,[379, 158]), (-1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(1,[125, 789]), (-1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [[(-1,[235]), (-1,[125]), (1,[123]), (1,[135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.affine (2,3,5,8)
def clause : Clause := [[(1,[235]), (-1,[258]), (-1,[238]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.affine (3,4,5,8)
def clause : Clause := [[(1,[345]), (-1,[358]), (1,[348]), (-1,[458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,9) true (by decide +kernel) (by decide +kernel),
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
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 1 5 6 8 false (651/1000) (66/125) (38/125) (2199289/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,1,5) false (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,1,5) false (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 1 5 true
              [(-1,[2]), (-1,[4, 5]), (1,[2, 5])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,5,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    signed_clause hs C127.terms (by simpa [C127.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,2,7,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,5,6,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,3,8,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,8,3,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C160.terms (by simpa [C160.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel true (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 78, 60], ⟨26, false, (63/125)⟩⟩, ⟨.polynomial 1, [17, 79, 53], ⟨36, false, (65333/100000)⟩⟩, ⟨.polynomial 2, [11, 57, 24], ⟨127, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [57, 30, 52, 41, 8], ⟨359, true, (22731/200000)⟩⟩, ⟨.polynomial 4, [90, 40, 76, 65, 1], ⟨14, true, (30879/250000)⟩⟩, ⟨.polynomial 5, [45, 85, 31, 88, 37, 87, 9], ⟨36, true, (76933/500000)⟩⟩, ⟨.polynomial 6, [67, 81, 42, 93, 65, 83, 21], ⟨127, true, (33103/250000)⟩⟩, ⟨.polynomial 7, [66, 80, 62, 86, 65, 82, 25], ⟨479, true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (112813/1000000)⟩, ⟨127, true, (33103/250000)⟩, ⟨36, true, (76933/500000)⟩, ⟨14, true, (30879/250000)⟩, ⟨359, true, (22731/200000)⟩, ⟨127, false, (194791/500000)⟩, ⟨36, false, (65333/100000)⟩, ⟨26, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 83, 44, 90, 59, 85, 23], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 9, [45, 83, 39, 86, 44, 84, 24], ⟨178, true, (112813/1000000)⟩⟩, ⟨.polynomial 10, [51, 65, 37, 69, 48, 3, 12], ⟨257, true, (111553/1000000)⟩⟩, ⟨.polynomial 11, [93, 67, 59, 96, 87, 75, 9], ⟨258, true, (14171/125000)⟩⟩, ⟨.polynomial 12, [7, 67, 48, 96, 84, 70, 21], ⟨47, true, (27529/250000)⟩⟩, ⟨.polynomial 13, [53, 59, 39, 66, 45, 62, 17], ⟨136, true, (4549/25000)⟩⟩, ⟨.polynomial 14, [55, 57, 41, 65, 52, 5, 16], ⟨357, true, (717/6250)⟩⟩, ⟨.polynomial 15, [55, 59, 41, 66, 47, 0, 19], ⟨367, true, (94033/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (94033/1000000)⟩, ⟨357, true, (717/6250)⟩, ⟨136, true, (4549/25000)⟩, ⟨47, true, (27529/250000)⟩, ⟨258, true, (14171/125000)⟩, ⟨257, true, (111553/1000000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 54, 38, 78, 71, 57, 25], ⟨457, true, (111553/1000000)⟩⟩, ⟨.polynomial 17, [104, 53, 6, 12, 92, 78, 22], ⟨27, true, (137593/1000000)⟩⟩, ⟨.polynomial 18, [100, 54, 3, 13, 93, 71, 23], ⟨37, true, (161769/1000000)⟩⟩, ⟨.polynomial 19, [94, 54, 44, 14, 93, 55, 24], ⟨78, true, (27529/250000)⟩⟩, ⟨.polynomial 20, [84, 54, 62, 81, 83, 55, 27], ⟨289, true, (104239/1000000)⟩⟩, ⟨.polynomial 21, [47, 82, 77, 62, 9, 58, 24], ⟨256, true, (100879/1000000)⟩⟩, ⟨.polynomial 22, [46, 83, 77, 63, 79, 58, 24], ⟨257, true, (128681/1000000)⟩⟩, ⟨.polynomial 23, [79, 57, 44, 84, 2, 60, 26], ⟨269, true, (12469/125000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (12469/125000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨256, true, (100879/1000000)⟩, ⟨289, true, (104239/1000000)⟩, ⟨78, true, (27529/250000)⟩, ⟨37, true, (161769/1000000)⟩, ⟨27, true, (137593/1000000)⟩, ⟨457, true, (111553/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [50, 77, 69, 65, 71, 61, 27], ⟨356, true, (98363/1000000)⟩⟩, ⟨.polynomial 25, [70, 59, 46, 78, 67, 62, 28], ⟨369, true, (98363/1000000)⟩⟩, ⟨.polynomial 26, [46, 67, 49, 62, 50, 61, 28], ⟨578, true, (21037/200000)⟩⟩, ⟨.polynomial 27, [115, 53, 87, 101, 105, 15, 31], ⟨26, true, (64853/500000)⟩⟩, ⟨.polynomial 28, [88, 1, 61, 16, 87, 54, 32], ⟨267, true, (48063/500000)⟩⟩, ⟨.polynomial 29, [112, 55, 108, 74, 111, 61, 37], ⟨68, true, (79367/500000)⟩⟩, ⟨.polynomial 30, [71, 75, 79, 62, 83, 56, 38], ⟨168, true, (18223/100000)⟩⟩, ⟨.polynomial 31, [3, 109, 91], ⟨24, true, (157853/500000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (157853/500000)⟩, ⟨168, true, (18223/100000)⟩, ⟨68, true, (79367/500000)⟩, ⟨267, true, (48063/500000)⟩, ⟨26, true, (64853/500000)⟩, ⟨578, true, (21037/200000)⟩, ⟨369, true, (98363/1000000)⟩, ⟨356, true, (98363/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [14, 107, 9], ⟨25, true, (179637/500000)⟩⟩, ⟨.polynomial 33, [15, 102, 88], ⟨29, true, (323593/1000000)⟩⟩, ⟨.polynomial 34, [28, 112, 86], ⟨34, true, (169933/500000)⟩⟩, ⟨.polynomial 35, [16, 104, 78], ⟨39, true, (347769/1000000)⟩⟩, ⟨.polynomial 36, [114, 6, 68], ⟨48, true, (172367/500000)⟩⟩, ⟨.polynomial 37, [17, 106, 57], ⟨89, true, (74029/250000)⟩⟩, ⟨.polynomial 38, [98, 16, 78], ⟨245, true, (286879/1000000)⟩⟩, ⟨.polynomial 39, [99, 10, 72], ⟨247, true, (141063/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (141063/500000)⟩, ⟨245, true, (286879/1000000)⟩, ⟨89, true, (74029/250000)⟩, ⟨48, true, (172367/500000)⟩, ⟨39, true, (347769/1000000)⟩, ⟨34, true, (169933/500000)⟩, ⟨29, true, (323593/1000000)⟩, ⟨25, true, (179637/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, true, (141063/500000)⟩, ⟨245, true, (286879/1000000)⟩, ⟨89, true, (74029/250000)⟩, ⟨48, true, (172367/500000)⟩, ⟨39, true, (347769/1000000)⟩, ⟨34, true, (169933/500000)⟩, ⟨29, true, (323593/1000000)⟩, ⟨25, true, (179637/500000)⟩, ⟨24, true, (157853/500000)⟩, ⟨168, true, (18223/100000)⟩, ⟨26, true, (64853/500000)⟩, ⟨369, true, (98363/1000000)⟩, ⟨356, true, (98363/1000000)⟩, ⟨269, true, (12469/125000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨256, true, (100879/1000000)⟩, ⟨27, true, (137593/1000000)⟩, ⟨457, true, (111553/1000000)⟩, ⟨367, true, (94033/1000000)⟩, ⟨136, true, (4549/25000)⟩, ⟨47, true, (27529/250000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨479, true, (112813/1000000)⟩, ⟨127, true, (33103/250000)⟩, ⟨36, true, (76933/500000)⟩, ⟨14, true, (30879/250000)⟩, ⟨359, true, (22731/200000)⟩, ⟨26, false, (63/125)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 89, 90, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 120, 121, 122, 125, 126, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 13, 56], ⟨249, true, (35719/125000)⟩⟩, ⟨.polynomial 41, [25, 74, 50], ⟨129, true, (79603/250000)⟩⟩, ⟨.polynomial 42, [73, 14, 65], ⟨345, true, (284363/1000000)⟩⟩, ⟨.polynomial 43, [74, 21, 61], ⟨347, true, (280033/1000000)⟩⟩, ⟨.polynomial 44, [75, 15, 60], ⟨349, true, (284363/1000000)⟩⟩, ⟨.polynomial 45, [22, 64, 58], ⟨145, true, (297553/1000000)⟩⟩, ⟨.polynomial 46, [66, 63, 15], ⟨148, true, (36823/100000)⟩⟩, ⟨.polynomial 47, [28, 56, 55], ⟨189, true, (298813/1000000)⟩⟩]
def state5 : List Endpoint := [⟨189, true, (298813/1000000)⟩, ⟨148, true, (36823/100000)⟩, ⟨145, true, (297553/1000000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨347, true, (280033/1000000)⟩, ⟨345, true, (284363/1000000)⟩, ⟨129, true, (79603/250000)⟩, ⟨249, true, (35719/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [11, 55], ⟨248, true, (22443/200000)⟩⟩, ⟨.polynomial 49, [10, 42], ⟨258, true, (9493/62500)⟩⟩, ⟨.polynomial 50, [87, 42], ⟨128, true, (112021/1000000)⟩⟩, ⟨.polynomial 51, [3, 48], ⟨289, true, (2042/15625)⟩⟩, ⟨.polynomial 52, [67, 45], ⟨578, true, (36929/250000)⟩⟩, ⟨.polynomial 53, [7], ⟨134, false, (702447/1000000)⟩⟩, ⟨.polynomial 54, [11], ⟨135, false, (715637/1000000)⟩⟩, ⟨.polynomial 55, [], ⟨348, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨135, false, (715637/1000000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨578, true, (36929/250000)⟩, ⟨289, true, (2042/15625)⟩, ⟨128, true, (112021/1000000)⟩, ⟨258, true, (9493/62500)⟩, ⟨248, true, (22443/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 92, 107, 26, 62, 59], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [64, 93, 108, 27, 110, 97, 3], ⟨136, false, (488023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [64, 32, 106, 34, 65, 57], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [65, 33, 107, 35, 103, 17, 71], ⟨179, true, (123381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [65, 93, 103, 36, 114, 101, 47], ⟨357, true, (75743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [65, 92, 112, 46, 108, 48, 82], ⟨569, true, (11911/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 93, 113, 47, 108, 44, 81], ⟨167, true, (49769/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [61, 76, 47, 37, 63, 59, 9], ⟨347, false, (677729/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (677729/1000000)⟩, ⟨167, true, (49769/500000)⟩, ⟨569, true, (11911/125000)⟩, ⟨357, true, (75743/500000)⟩, ⟨179, true, (123381/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨136, false, (488023/1000000)⟩, ⟨56, false, (597/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [61, 4, 97, 48, 61], ⟨127, false, (359201/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [62, 5, 98, 49, 104, 44, 36], ⟨367, true, (108607/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [63, 6, 99, 50, 27, 20, 87], ⟨457, true, (16761/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [64, 7, 100, 51, 42, 81, 5], ⟨567, true, (126169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [64, 91, 40, 99, 121, 54, 118], ⟨16, true, (49107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [5, 87, 3, 100, 56, 90, 79], ⟨569, true, (47917/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [15, 83, 52, 9, 97, 81, 39], ⟨678, true, (6993/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 84, 90, 4, 122, 120, 2], ⟨67, true, (124571/1000000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (124571/1000000)⟩, ⟨678, true, (6993/62500)⟩, ⟨569, true, (47917/500000)⟩, ⟨16, true, (49107/500000)⟩, ⟨567, true, (126169/1000000)⟩, ⟨457, true, (16761/100000)⟩, ⟨367, true, (108607/1000000)⟩, ⟨127, false, (359201/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [66, 85, 91, 5, 23, 22, 21], ⟨278, true, (118493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [67, 86, 92, 6, 69, 19], ⟨347, false, (568451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [67, 85, 91, 97, 42, 41, 129], ⟨26, true, (187469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [68, 86, 92, 98, 40, 129, 127], ⟨36, true, (204723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [69, 87, 93, 99, 36, 50, 3], ⟨267, true, (76037/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [70, 88, 94, 100, 36, 112, 25], ⟨269, true, (1719/12500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [71, 89, 95, 101, 110, 107, 106], ⟨136, true, (110529/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [72, 90, 96, 102, 35, 18, 105], ⟨367, true, (140433/1000000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (140433/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨269, true, (1719/12500)⟩, ⟨267, true, (76037/500000)⟩, ⟨36, true, (204723/1000000)⟩, ⟨26, true, (187469/1000000)⟩, ⟨347, false, (568451/1000000)⟩, ⟨278, true, (118493/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨367, true, (140433/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨269, true, (1719/12500)⟩, ⟨267, true, (76037/500000)⟩, ⟨36, true, (204723/1000000)⟩, ⟨26, true, (187469/1000000)⟩, ⟨347, false, (568451/1000000)⟩, ⟨67, true, (124571/1000000)⟩, ⟨678, true, (6993/62500)⟩, ⟨569, true, (47917/500000)⟩, ⟨567, true, (126169/1000000)⟩, ⟨457, true, (16761/100000)⟩, ⟨127, false, (359201/1000000)⟩, ⟨167, true, (49769/500000)⟩, ⟨357, true, (75743/500000)⟩, ⟨179, true, (123381/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨136, false, (488023/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (715637/1000000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨578, true, (36929/250000)⟩, ⟨128, true, (112021/1000000)⟩, ⟨189, true, (298813/1000000)⟩, ⟨148, true, (36823/100000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨345, true, (284363/1000000)⟩, ⟨129, true, (79603/250000)⟩, ⟨89, true, (74029/250000)⟩, ⟨48, true, (172367/500000)⟩, ⟨39, true, (347769/1000000)⟩, ⟨34, true, (169933/500000)⟩, ⟨29, true, (323593/1000000)⟩, ⟨24, true, (157853/500000)⟩, ⟨356, true, (98363/1000000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨47, true, (27529/250000)⟩, ⟨137, true, (38003/250000)⟩, ⟨479, true, (112813/1000000)⟩, ⟨359, true, (22731/200000)⟩, ⟨26, false, (63/125)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 35, 37, 38, 42, 43, 44, 45, 46, 48, 52, 54, 60, 62, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [46, 60, 64, 70, 26, 40, 71], ⟨369, true, (133961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [45, 16, 40, 67, 35, 98, 34], ⟨27, true, (177997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [46, 17, 41, 68, 34, 98, 33], ⟨37, true, (93541/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [47, 18, 42, 69, 33, 92, 32], ⟨78, true, (179779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [48, 19, 43, 70, 86, 32], ⟨127, true, (5697/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [49, 20, 44, 71, 50, 48], ⟨478, false, (584303/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [50, 21, 45, 72, 31, 30], ⟨178, true, (63607/500000)⟩⟩, ⟨.polynomial 0, [12, 101, 88], ⟨24, true, (373469/1000000)⟩⟩]
def state10 : List Endpoint := [⟨24, true, (373469/1000000)⟩, ⟨178, true, (63607/500000)⟩, ⟨478, false, (584303/1000000)⟩, ⟨127, true, (5697/40000)⟩, ⟨78, true, (179779/1000000)⟩, ⟨37, true, (93541/500000)⟩, ⟨27, true, (177997/1000000)⟩, ⟨369, true, (133961/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [6, 100, 44], ⟨25, true, (199839/500000)⟩⟩, ⟨.polynomial 57, [7, 96, 88], ⟨29, true, (363997/1000000)⟩⟩, ⟨.polynomial 1, [14, 104, 87], ⟨34, true, (390723/1000000)⟩⟩, ⟨.polynomial 58, [8, 103, 25], ⟨35, true, (26973/62500)⟩⟩, ⟨.polynomial 59, [9, 99, 84], ⟨39, true, (186541/500000)⟩⟩, ⟨.polynomial 60, [50, 105, 24], ⟨45, true, (185363/500000)⟩⟩, ⟨.polynomial 61, [106, 21, 24], ⟨56, true, (17187/50000)⟩⟩, ⟨.polynomial 62, [107, 11, 37], ⟨58, true, (84099/200000)⟩⟩]
def state11 : List Endpoint := [⟨58, true, (84099/200000)⟩, ⟨56, true, (17187/50000)⟩, ⟨45, true, (185363/500000)⟩, ⟨39, true, (186541/500000)⟩, ⟨35, true, (26973/62500)⟩, ⟨34, true, (390723/1000000)⟩, ⟨29, true, (363997/1000000)⟩, ⟨25, true, (199839/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [12, 103, 74], ⟨89, true, (365779/1000000)⟩⟩, ⟨.polynomial 64, [98, 20, 82], ⟨247, true, (169037/500000)⟩⟩, ⟨.polynomial 65, [99, 20, 81], ⟨249, true, (1011/3125)⟩⟩, ⟨.polynomial 2, [14, 98, 34], ⟨129, true, (179403/500000)⟩⟩, ⟨.polynomial 66, [97, 20, 85], ⟨347, true, (326433/1000000)⟩⟩, ⟨.polynomial 67, [98, 20, 84], ⟨349, true, (319961/1000000)⟩⟩, ⟨.polynomial 68, [60, 94, 37], ⟨139, true, (368393/1000000)⟩⟩, ⟨.polynomial 69, [34, 89, 85], ⟨145, true, (35361/100000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (35361/100000)⟩, ⟨139, true, (368393/1000000)⟩, ⟨349, true, (319961/1000000)⟩, ⟨347, true, (326433/1000000)⟩, ⟨129, true, (179403/500000)⟩, ⟨249, true, (1011/3125)⟩, ⟨247, true, (169037/500000)⟩, ⟨89, true, (365779/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [89, 88, 32], ⟨478, true, (9309/31250)⟩⟩, ⟨.polynomial 71, [87, 35, 38], ⟨156, true, (318707/1000000)⟩⟩, ⟨.polynomial 72, [88, 48, 19], ⟨158, true, (36793/100000)⟩⟩, ⟨.polynomial 73, [20, 42, 85], ⟨189, true, (68719/200000)⟩⟩, ⟨.polynomial 74, [113, 63, 112, 103, 45], ⟨235, true, (99623/1000000)⟩⟩, ⟨.polynomial 75, [104, 102, 64, 103, 46], ⟨358, true, (99623/1000000)⟩⟩, ⟨.polynomial 76, [104, 29, 7, 103, 47], ⟨389, true, (9573/100000)⟩⟩, ⟨.polynomial 3, [58, 92, 106, 99, 78], ⟨359, true, (114521/1000000)⟩⟩]
def state13 : List Endpoint := [⟨359, true, (114521/1000000)⟩, ⟨389, true, (9573/100000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨235, true, (99623/1000000)⟩, ⟨189, true, (68719/200000)⟩, ⟨158, true, (36793/100000)⟩, ⟨156, true, (318707/1000000)⟩, ⟨478, true, (9309/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [101, 93, 100, 5, 79], ⟨589, true, (6533/62500)⟩⟩, ⟨.polynomial 4, [130, 99, 123, 115, 45], ⟨14, true, (133963/1000000)⟩⟩, ⟨.polynomial 78, [16, 49, 113, 100, 46], ⟨479, true, (70101/500000)⟩⟩, ⟨.polynomial 79, [16, 96, 15, 103, 79], ⟨259, true, (110247/1000000)⟩⟩, ⟨.polynomial 80, [96, 25, 109, 22, 6, 130, 89], ⟨356, true, (106349/1000000)⟩⟩, ⟨.polynomial 6, [119, 129, 103, 28, 19, 130, 91], ⟨127, true, (979/6250)⟩⟩, ⟨.polynomial 8, [116, 130, 104, 26, 17, 131, 92], ⟨137, true, (159369/1000000)⟩⟩, ⟨.polynomial 9, [105, 23, 14, 132, 64, 131, 93], ⟨178, true, (18307/125000)⟩⟩]
def state14 : List Endpoint := [⟨178, true, (18307/125000)⟩, ⟨137, true, (159369/1000000)⟩, ⟨127, true, (979/6250)⟩, ⟨356, true, (106349/1000000)⟩, ⟨259, true, (110247/1000000)⟩, ⟨479, true, (70101/500000)⟩, ⟨14, true, (133963/1000000)⟩, ⟨589, true, (6533/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨178, true, (18307/125000)⟩, ⟨137, true, (159369/1000000)⟩, ⟨127, true, (979/6250)⟩, ⟨356, true, (106349/1000000)⟩, ⟨259, true, (110247/1000000)⟩, ⟨479, true, (70101/500000)⟩, ⟨14, true, (133963/1000000)⟩, ⟨589, true, (6533/62500)⟩, ⟨359, true, (114521/1000000)⟩, ⟨389, true, (9573/100000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨235, true, (99623/1000000)⟩, ⟨189, true, (68719/200000)⟩, ⟨156, true, (318707/1000000)⟩, ⟨145, true, (35361/100000)⟩, ⟨349, true, (319961/1000000)⟩, ⟨347, true, (326433/1000000)⟩, ⟨129, true, (179403/500000)⟩, ⟨249, true, (1011/3125)⟩, ⟨247, true, (169037/500000)⟩, ⟨89, true, (365779/1000000)⟩, ⟨58, true, (84099/200000)⟩, ⟨56, true, (17187/50000)⟩, ⟨45, true, (185363/500000)⟩, ⟨39, true, (186541/500000)⟩, ⟨35, true, (26973/62500)⟩, ⟨34, true, (390723/1000000)⟩, ⟨29, true, (363997/1000000)⟩, ⟨24, true, (373469/1000000)⟩, ⟨478, false, (584303/1000000)⟩, ⟨27, true, (177997/1000000)⟩, ⟨369, true, (133961/1000000)⟩, ⟨367, true, (140433/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨267, true, (76037/500000)⟩, ⟨26, true, (187469/1000000)⟩, ⟨347, false, (568451/1000000)⟩, ⟨569, true, (47917/500000)⟩, ⟨457, true, (16761/100000)⟩, ⟨179, true, (123381/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨136, false, (488023/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨135, false, (715637/1000000)⟩, ⟨134, false, (702447/1000000)⟩, ⟨128, true, (112021/1000000)⟩, ⟨345, true, (284363/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 38, 39, 40, 41, 43, 45, 46, 49, 51, 55, 56, 57, 58, 59, 60, 61, 63, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [78, 83, 13, 86, 3, 46, 41], ⟨258, true, (20753/125000)⟩⟩, ⟨.polynomial 82, [47, 32, 13, 88, 18, 77, 42], ⟨289, true, (82301/500000)⟩⟩, ⟨.polynomial 83, [13, 74, 5, 87, 89, 16, 47], ⟨256, true, (124261/1000000)⟩⟩, ⟨.polynomial 22, [69, 88, 85, 17, 7, 74, 54], ⟨257, true, (143523/1000000)⟩⟩, ⟨.polynomial 24, [71, 85, 80, 18, 14, 76, 56], ⟨356, true, (27099/250000)⟩⟩, ⟨.polynomial 84, [105, 10, 96, 24, 32, 76, 62], ⟨47, true, (13609/100000)⟩⟩, ⟨.polynomial 85, [106, 72, 23, 101, 97, 2, 68], ⟨157, true, (9619/100000)⟩⟩, ⟨.polynomial 29, [33, 74, 30, 83, 32, 76, 63], ⟨68, true, (96381/500000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (96381/500000)⟩, ⟨157, true, (9619/100000)⟩, ⟨47, true, (13609/100000)⟩, ⟨356, true, (27099/250000)⟩, ⟨257, true, (143523/1000000)⟩, ⟨256, true, (124261/1000000)⟩, ⟨289, true, (82301/500000)⟩, ⟨258, true, (20753/125000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [22, 84, 86, 77, 89, 75, 64], ⟨168, true, (97143/500000)⟩⟩, ⟨.polynomial 86, [56, 48, 23, 84, 90, 75, 53], ⟨479, true, (75067/500000)⟩⟩, ⟨.polynomial 32, [40, 105, 6], ⟨25, true, (10363/25000)⟩⟩, ⟨.polynomial 87, [5, 106, 49], ⟨45, true, (3967/10000)⟩⟩, ⟨.polynomial 36, [109, 4, 81], ⟨48, true, (189381/500000)⟩⟩, ⟨.polynomial 38, [97, 10, 87], ⟨245, true, (310261/1000000)⟩⟩, ⟨.polynomial 88, [10, 16, 7], ⟨125, true, (396353/1000000)⟩⟩, ⟨.polynomial 41, [17, 97, 54], ⟨129, true, (373021/1000000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (373021/1000000)⟩, ⟨125, true, (396353/1000000)⟩, ⟨245, true, (310261/1000000)⟩, ⟨48, true, (189381/500000)⟩, ⟨45, true, (3967/10000)⟩, ⟨25, true, (10363/25000)⟩, ⟨479, true, (75067/500000)⟩, ⟨168, true, (97143/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [96, 11, 90], ⟨345, true, (73599/250000)⟩⟩, ⟨.polynomial 45, [55, 88, 10], ⟨145, true, (223/625)⟩⟩, ⟨.polynomial 89, [89, 8, 57], ⟨149, true, (73303/200000)⟩⟩, ⟨.polynomial 47, [19, 58, 84], ⟨189, true, (362837/1000000)⟩⟩, ⟨.polynomial 90, [48, 80], ⟨28, true, (98573/1000000)⟩⟩, ⟨.polynomial 91, [40, 50], ⟨278, true, (144977/1000000)⟩⟩, ⟨.polynomial 92, [6, 71], ⟨128, true, (121423/1000000)⟩⟩, ⟨.polynomial 53, [5], ⟨134, false, (402/625)⟩⟩]
def state17 : List Endpoint := [⟨134, false, (402/625)⟩, ⟨128, true, (121423/1000000)⟩, ⟨278, true, (144977/1000000)⟩, ⟨28, true, (98573/1000000)⟩, ⟨189, true, (362837/1000000)⟩, ⟨149, true, (73303/200000)⟩, ⟨145, true, (223/625)⟩, ⟨345, true, (73599/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [7], ⟨135, false, (176401/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [89, 109, 122, 60, 124, 113, 1], ⟨136, false, (444747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [90, 110, 123, 61, 14, 12], ⟨456, true, (47643/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [90, 23, 122, 57, 125, 113, 37], ⟨378, true, (23677/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [91, 24, 123, 58, 119, 12, 96], ⟨179, true, (130741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [91, 111, 119, 59, 54, 40, 37], ⟨357, true, (19733/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [92, 112, 120, 60, 52, 27, 67], ⟨567, true, (70241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [93, 113, 121, 61, 52, 30, 38], ⟨578, true, (41379/250000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (41379/250000)⟩, ⟨567, true, (70241/500000)⟩, ⟨357, true, (19733/125000)⟩, ⟨179, true, (130741/1000000)⟩, ⟨378, true, (23677/250000)⟩, ⟨456, true, (47643/500000)⟩, ⟨136, false, (444747/1000000)⟩, ⟨135, false, (176401/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [90, 5, 29, 116, 118, 111, 42], ⟨368, true, (23473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [73, 103, 67, 117, 133, 39, 126], ⟨16, true, (51717/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [91, 5, 116, 36, 91], ⟨127, false, (351841/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [92, 6, 117, 37, 21, 17, 108], ⟨457, true, (184973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [93, 7, 118, 38, 34, 16], ⟨789, true, (48007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [13, 109, 70, 117, 52, 18], ⟨469, true, (99257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [74, 108, 70, 118, 46, 111, 104], ⟨569, true, (2413/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [14, 32, 40, 9, 6, 106, 30], ⟨678, true, (57891/500000)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (57891/500000)⟩, ⟨569, true, (2413/25000)⟩, ⟨469, true, (99257/1000000)⟩, ⟨789, true, (48007/500000)⟩, ⟨457, true, (184973/1000000)⟩, ⟨127, false, (351841/1000000)⟩, ⟨16, true, (51717/500000)⟩, ⟨368, true, (23473/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨678, true, (57891/500000)⟩, ⟨569, true, (2413/25000)⟩, ⟨469, true, (99257/1000000)⟩, ⟨789, true, (48007/500000)⟩, ⟨457, true, (184973/1000000)⟩, ⟨127, false, (351841/1000000)⟩, ⟨16, true, (51717/500000)⟩, ⟨368, true, (23473/250000)⟩, ⟨578, true, (41379/250000)⟩, ⟨567, true, (70241/500000)⟩, ⟨357, true, (19733/125000)⟩, ⟨179, true, (130741/1000000)⟩, ⟨378, true, (23677/250000)⟩, ⟨456, true, (47643/500000)⟩, ⟨136, false, (444747/1000000)⟩, ⟨134, false, (402/625)⟩, ⟨128, true, (121423/1000000)⟩, ⟨278, true, (144977/1000000)⟩, ⟨28, true, (98573/1000000)⟩, ⟨129, true, (373021/1000000)⟩, ⟨125, true, (396353/1000000)⟩, ⟨48, true, (189381/500000)⟩, ⟨25, true, (10363/25000)⟩, ⟨479, true, (75067/500000)⟩, ⟨157, true, (9619/100000)⟩, ⟨47, true, (13609/100000)⟩, ⟨356, true, (27099/250000)⟩, ⟨257, true, (143523/1000000)⟩, ⟨256, true, (124261/1000000)⟩, ⟨289, true, (82301/500000)⟩, ⟨178, true, (18307/125000)⟩, ⟨137, true, (159369/1000000)⟩, ⟨259, true, (110247/1000000)⟩, ⟨359, true, (114521/1000000)⟩, ⟨389, true, (9573/100000)⟩, ⟨235, true, (99623/1000000)⟩, ⟨349, true, (319961/1000000)⟩, ⟨347, true, (326433/1000000)⟩, ⟨249, true, (1011/3125)⟩, ⟨247, true, (169037/500000)⟩, ⟨89, true, (365779/1000000)⟩, ⟨56, true, (17187/50000)⟩, ⟨39, true, (186541/500000)⟩, ⟨35, true, (26973/62500)⟩, ⟨34, true, (390723/1000000)⟩, ⟨29, true, (363997/1000000)⟩, ⟨24, true, (373469/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 24, 25, 27, 29, 30, 33, 34, 35, 36, 37, 38, 40, 41, 44, 48, 49, 51, 55, 56, 58, 59, 60, 62, 64, 65, 66, 67, 68, 73, 80, 82, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 124, 125, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 24, 73, 4, 94, 41, 6], ⟨67, true, (68433/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [58, 25, 74, 5, 60, 16], ⟨347, false, (104957/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [58, 71, 73, 15, 48, 24, 20], ⟨26, true, (106361/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [59, 72, 74, 16, 47, 46, 98], ⟨36, true, (215929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [60, 73, 75, 17, 91, 39, 89], ⟨236, true, (94279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [61, 74, 76, 18, 89, 25, 21], ⟨126, true, (58269/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [62, 75, 77, 19, 45, 33, 23], ⟨267, true, (181397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [63, 76, 78, 20, 45, 39, 36], ⟨269, true, (16221/100000)⟩⟩]
def state20 : List Endpoint := [⟨269, true, (16221/100000)⟩, ⟨267, true, (181397/1000000)⟩, ⟨126, true, (58269/250000)⟩, ⟨236, true, (94279/1000000)⟩, ⟨36, true, (215929/1000000)⟩, ⟨26, true, (106361/500000)⟩, ⟨347, false, (104957/200000)⟩, ⟨67, true, (68433/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [64, 77, 79, 21, 45, 18, 20], ⟨367, true, (75839/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [65, 78, 80, 22, 45, 42, 43], ⟨369, true, (142681/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [64, 21, 33, 83, 56, 107, 55], ⟨27, true, (200493/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [65, 22, 34, 84, 55, 107, 53], ⟨37, true, (5147/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [66, 23, 35, 85, 33, 101, 52], ⟨78, true, (3156/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [67, 24, 36, 86, 97, 32], ⟨127, true, (6267/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [68, 25, 37, 87, 69, 67], ⟨478, false, (287337/500000)⟩⟩, ⟨.polynomial 0, [12, 109, 98], ⟨24, true, (199361/500000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (199361/500000)⟩, ⟨478, false, (287337/500000)⟩, ⟨127, true, (6267/40000)⟩, ⟨78, true, (3156/15625)⟩, ⟨37, true, (5147/25000)⟩, ⟨27, true, (200493/1000000)⟩, ⟨369, true, (142681/1000000)⟩, ⟨367, true, (75839/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [5, 108, 43], ⟨25, true, (54627/125000)⟩⟩, ⟨.polynomial 1, [13, 111, 97], ⟨34, true, (401929/1000000)⟩⟩, ⟨.polynomial 58, [6, 110, 28], ⟨35, true, (57093/125000)⟩⟩, ⟨.polynomial 60, [44, 111, 23], ⟨45, true, (414063/1000000)⟩⟩, ⟨.polynomial 61, [112, 19, 29], ⟨56, true, (92587/250000)⟩⟩, ⟨.polynomial 62, [113, 8, 29], ⟨58, true, (921/2000)⟩⟩, ⟨.polynomial 93, [105, 50, 35], ⟨245, true, (312547/1000000)⟩⟩, ⟨.polynomial 64, [106, 16, 95], ⟨247, true, (367397/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (367397/1000000)⟩, ⟨245, true, (312547/1000000)⟩, ⟨58, true, (921/2000)⟩, ⟨56, true, (92587/250000)⟩, ⟨45, true, (414063/1000000)⟩, ⟨35, true, (57093/125000)⟩, ⟨34, true, (401929/1000000)⟩, ⟨25, true, (54627/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [107, 16, 26], ⟨249, true, (354467/1000000)⟩⟩, ⟨.polynomial 94, [52, 11, 49], ⟨125, true, (99097/250000)⟩⟩, ⟨.polynomial 2, [12, 108, 37], ⟨129, true, (5944/15625)⟩⟩, ⟨.polynomial 95, [107, 53, 40], ⟨345, true, (148341/500000)⟩⟩, ⟨.polynomial 66, [108, 19, 100], ⟨347, true, (168839/500000)⟩⟩, ⟨.polynomial 67, [109, 19, 31], ⟨349, true, (167469/500000)⟩⟩, ⟨.polynomial 68, [61, 106, 41], ⟨139, true, (38311/100000)⟩⟩, ⟨.polynomial 69, [35, 104, 55], ⟨145, true, (374163/1000000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (374163/1000000)⟩, ⟨139, true, (38311/100000)⟩, ⟨349, true, (167469/500000)⟩, ⟨347, true, (168839/500000)⟩, ⟨345, true, (148341/500000)⟩, ⟨129, true, (5944/15625)⟩, ⟨125, true, (99097/250000)⟩, ⟨249, true, (354467/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨145, true, (374163/1000000)⟩, ⟨139, true, (38311/100000)⟩, ⟨349, true, (167469/500000)⟩, ⟨347, true, (168839/500000)⟩, ⟨345, true, (148341/500000)⟩, ⟨129, true, (5944/15625)⟩, ⟨125, true, (99097/250000)⟩, ⟨249, true, (354467/1000000)⟩, ⟨247, true, (367397/1000000)⟩, ⟨245, true, (312547/1000000)⟩, ⟨58, true, (921/2000)⟩, ⟨56, true, (92587/250000)⟩, ⟨45, true, (414063/1000000)⟩, ⟨35, true, (57093/125000)⟩, ⟨34, true, (401929/1000000)⟩, ⟨25, true, (54627/125000)⟩, ⟨24, true, (199361/500000)⟩, ⟨478, false, (287337/500000)⟩, ⟨78, true, (3156/15625)⟩, ⟨37, true, (5147/25000)⟩, ⟨27, true, (200493/1000000)⟩, ⟨369, true, (142681/1000000)⟩, ⟨367, true, (75839/500000)⟩, ⟨267, true, (181397/1000000)⟩, ⟨126, true, (58269/250000)⟩, ⟨236, true, (94279/1000000)⟩, ⟨26, true, (106361/500000)⟩, ⟨347, false, (104957/200000)⟩, ⟨67, true, (68433/500000)⟩, ⟨678, true, (57891/500000)⟩, ⟨569, true, (2413/25000)⟩, ⟨789, true, (48007/500000)⟩, ⟨457, true, (184973/1000000)⟩, ⟨127, false, (351841/1000000)⟩, ⟨368, true, (23473/250000)⟩, ⟨578, true, (41379/250000)⟩, ⟨179, true, (130741/1000000)⟩, ⟨456, true, (47643/500000)⟩, ⟨136, false, (444747/1000000)⟩, ⟨134, false, (402/625)⟩, ⟨128, true, (121423/1000000)⟩, ⟨28, true, (98573/1000000)⟩, ⟨48, true, (189381/500000)⟩, ⟨479, true, (75067/500000)⟩, ⟨157, true, (9619/100000)⟩, ⟨356, true, (27099/250000)⟩, ⟨178, true, (18307/125000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 43, 45, 46, 47, 48, 50, 53, 55, 56, 58, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 96, [37, 71, 69], ⟨458, true, (140643/500000)⟩⟩, ⟨.polynomial 97, [74, 44, 37], ⟨149, true, (2991/8000)⟩⟩, ⟨.polynomial 70, [74, 73, 31], ⟨478, true, (150891/500000)⟩⟩, ⟨.polynomial 72, [47, 38, 49], ⟨158, true, (204081/500000)⟩⟩, ⟨.polynomial 73, [50, 40, 35], ⟨189, true, (373211/1000000)⟩⟩, ⟨.polynomial 74, [91, 50, 30, 83, 43], ⟨235, true, (28159/250000)⟩⟩, ⟨.polynomial 98, [92, 27, 31, 7, 44], ⟨239, true, (13881/125000)⟩⟩, ⟨.polynomial 75, [85, 41, 52, 84, 45], ⟨358, true, (56133/500000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (56133/500000)⟩, ⟨239, true, (13881/125000)⟩, ⟨235, true, (28159/250000)⟩, ⟨189, true, (373211/1000000)⟩, ⟨158, true, (204081/500000)⟩, ⟨478, true, (150891/500000)⟩, ⟨149, true, (2991/8000)⟩, ⟨458, true, (140643/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [85, 29, 9, 42, 46], ⟨389, true, (22143/200000)⟩⟩, ⟨.polynomial 99, [21, 92, 103, 18, 76], ⟨456, true, (48967/500000)⟩⟩, ⟨.polynomial 100, [90, 8, 12, 84, 49], ⟨469, true, (51243/500000)⟩⟩, ⟨.polynomial 3, [15, 81, 89, 86, 68], ⟨359, true, (3641/31250)⟩⟩, ⟨.polynomial 77, [11, 82, 87, 8, 69], ⟨589, true, (55699/500000)⟩⟩, ⟨.polynomial 4, [110, 86, 103, 97, 46], ⟨14, true, (68383/500000)⟩⟩, ⟨.polynomial 101, [34, 87, 104, 22, 47], ⟨47, true, (75053/500000)⟩⟩, ⟨.polynomial 78, [23, 51, 97, 88, 48], ⟨479, true, (161103/1000000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (161103/1000000)⟩, ⟨47, true, (75053/500000)⟩, ⟨14, true, (68383/500000)⟩, ⟨589, true, (55699/500000)⟩, ⟨359, true, (3641/31250)⟩, ⟨469, true, (51243/500000)⟩, ⟨456, true, (48967/500000)⟩, ⟨389, true, (22143/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [23, 86, 21, 91, 70], ⟨259, true, (118739/1000000)⟩⟩, ⟨.polynomial 80, [86, 31, 51, 29, 9, 111, 80], ⟨356, true, (115137/1000000)⟩⟩, ⟨.polynomial 6, [102, 110, 91, 33, 26, 111, 82], ⟨127, true, (53/320)⟩⟩, ⟨.polynomial 8, [100, 111, 92, 32, 22, 112, 83], ⟨137, true, (82139/500000)⟩⟩, ⟨.polynomial 102, [90, 5, 18, 112, 95, 110, 77], ⟨79, true, (99689/1000000)⟩⟩, ⟨.polynomial 103, [27, 55, 17, 46, 61, 3, 59], ⟨258, true, (5041/25000)⟩⟩, ⟨.polynomial 82, [62, 43, 17, 47, 27, 56, 60], ⟨289, true, (198379/1000000)⟩⟩, ⟨.polynomial 83, [17, 97, 5, 107, 48, 23, 62], ⟨256, true, (147103/1000000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (147103/1000000)⟩, ⟨289, true, (198379/1000000)⟩, ⟨258, true, (5041/25000)⟩, ⟨79, true, (99689/1000000)⟩, ⟨137, true, (82139/500000)⟩, ⟨127, true, (53/320)⟩, ⟨356, true, (115137/1000000)⟩, ⟨259, true, (118739/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 104, [49, 22, 45, 108, 17, 98, 63], ⟨269, true, (82503/500000)⟩⟩, ⟨.polynomial 22, [93, 109, 107, 25, 8, 98, 79], ⟨257, true, (18527/125000)⟩⟩, ⟨.polynomial 105, [123, 15, 31, 120, 114, 109, 91], ⟨146, true, (93051/1000000)⟩⟩, ⟨.polynomial 85, [124, 95, 32, 119, 115, 1, 92], ⟨157, true, (2511/25000)⟩⟩, ⟨.polynomial 106, [27, 118, 38, 101, 70, 0, 92], ⟨178, true, (77557/500000)⟩⟩, ⟨.polynomial 29, [43, 98, 41, 63, 42, 100, 88], ⟨68, true, (51571/250000)⟩⟩, ⟨.polynomial 30, [30, 64, 108, 101, 111, 99, 89], ⟨168, true, (99093/500000)⟩⟩, ⟨.polynomial 107, [101, 102, 29, 100, 106, 0, 88], ⟨689, true, (107457/1000000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (107457/1000000)⟩, ⟨168, true, (99093/500000)⟩, ⟨68, true, (51571/250000)⟩, ⟨178, true, (77557/500000)⟩, ⟨157, true, (2511/25000)⟩, ⟨146, true, (93051/1000000)⟩, ⟨257, true, (18527/125000)⟩, ⟨269, true, (82503/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 108, [10, 11, 42, 114, 73, 100, 98], ⟨789, true, (20897/200000)⟩⟩, ⟨.polynomial 32, [53, 125, 7], ⟨25, true, (441709/1000000)⟩⟩, ⟨.polynomial 33, [54, 13, 116], ⟨29, true, (196591/500000)⟩⟩, ⟨.polynomial 35, [54, 14, 111], ⟨39, true, (398569/1000000)⟩⟩, ⟨.polynomial 87, [21, 128, 68], ⟨45, true, (428079/1000000)⟩⟩, ⟨.polynomial 36, [131, 7, 108], ⟨48, true, (98071/250000)⟩⟩, ⟨.polynomial 37, [56, 17, 5], ⟨89, true, (203079/500000)⟩⟩, ⟨.polynomial 38, [122, 15, 29], ⟨245, true, (338037/1000000)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (338037/1000000)⟩, ⟨89, true, (203079/500000)⟩, ⟨48, true, (98071/250000)⟩, ⟨45, true, (428079/1000000)⟩, ⟨39, true, (398569/1000000)⟩, ⟨29, true, (196591/500000)⟩, ⟨25, true, (441709/1000000)⟩, ⟨789, true, (20897/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨245, true, (338037/1000000)⟩, ⟨89, true, (203079/500000)⟩, ⟨48, true, (98071/250000)⟩, ⟨45, true, (428079/1000000)⟩, ⟨39, true, (398569/1000000)⟩, ⟨29, true, (196591/500000)⟩, ⟨25, true, (441709/1000000)⟩, ⟨789, true, (20897/200000)⟩, ⟨689, true, (107457/1000000)⟩, ⟨68, true, (51571/250000)⟩, ⟨178, true, (77557/500000)⟩, ⟨157, true, (2511/25000)⟩, ⟨146, true, (93051/1000000)⟩, ⟨257, true, (18527/125000)⟩, ⟨269, true, (82503/500000)⟩, ⟨256, true, (147103/1000000)⟩, ⟨289, true, (198379/1000000)⟩, ⟨258, true, (5041/25000)⟩, ⟨79, true, (99689/1000000)⟩, ⟨137, true, (82139/500000)⟩, ⟨127, true, (53/320)⟩, ⟨356, true, (115137/1000000)⟩, ⟨259, true, (118739/1000000)⟩, ⟨479, true, (161103/1000000)⟩, ⟨47, true, (75053/500000)⟩, ⟨14, true, (68383/500000)⟩, ⟨589, true, (55699/500000)⟩, ⟨359, true, (3641/31250)⟩, ⟨469, true, (51243/500000)⟩, ⟨456, true, (48967/500000)⟩, ⟨389, true, (22143/200000)⟩, ⟨358, true, (56133/500000)⟩, ⟨235, true, (28159/250000)⟩, ⟨478, true, (150891/500000)⟩, ⟨347, true, (168839/500000)⟩, ⟨247, true, (367397/1000000)⟩, ⟨58, true, (921/2000)⟩, ⟨56, true, (92587/250000)⟩, ⟨35, true, (57093/125000)⟩, ⟨34, true, (401929/1000000)⟩, ⟨24, true, (199361/500000)⟩, ⟨478, false, (287337/500000)⟩, ⟨27, true, (200493/1000000)⟩, ⟨369, true, (142681/1000000)⟩, ⟨367, true, (75839/500000)⟩, ⟨267, true, (181397/1000000)⟩, ⟨126, true, (58269/250000)⟩, ⟨236, true, (94279/1000000)⟩, ⟨26, true, (106361/500000)⟩, ⟨347, false, (104957/200000)⟩, ⟨67, true, (68433/500000)⟩, ⟨569, true, (2413/25000)⟩, ⟨457, true, (184973/1000000)⟩, ⟨127, false, (351841/1000000)⟩, ⟨179, true, (130741/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 43, 48, 50, 51, 53, 54, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 109, [56, 53, 81], ⟨124, false, (855841/1000000)⟩⟩, ⟨.polynomial 40, [90, 15, 29], ⟨249, true, (90123/250000)⟩⟩, ⟨.polynomial 88, [15, 22, 13], ⟨125, true, (414281/1000000)⟩⟩, ⟨.polynomial 41, [23, 91, 57], ⟨129, true, (194683/500000)⟩⟩, ⟨.polynomial 42, [90, 25, 33], ⟨345, true, (306071/1000000)⟩⟩, ⟨.polynomial 44, [91, 48, 33], ⟨349, true, (338167/1000000)⟩⟩, ⟨.polynomial 110, [55, 64, 39], ⟨378, false, (472003/1000000)⟩⟩, ⟨.polynomial 45, [59, 88, 18], ⟨145, true, (378413/1000000)⟩⟩]
def state29 : List Endpoint := [⟨145, true, (378413/1000000)⟩, ⟨378, false, (472003/1000000)⟩, ⟨349, true, (338167/1000000)⟩, ⟨345, true, (306071/1000000)⟩, ⟨129, true, (194683/500000)⟩, ⟨125, true, (414281/1000000)⟩, ⟨249, true, (90123/250000)⟩, ⟨124, false, (855841/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 89, [89, 31, 62], ⟨149, true, (96211/250000)⟩⟩, ⟨.polynomial 47, [19, 63, 16], ⟨189, true, (19517/50000)⟩⟩, ⟨.polynomial 90, [50, 81], ⟨28, true, (105239/1000000)⟩⟩, ⟨.polynomial 111, [20, 70], ⟨268, true, (52327/500000)⟩⟩, ⟨.polynomial 91, [47, 53], ⟨278, true, (16101/100000)⟩⟩, ⟨.polynomial 92, [9, 73], ⟨128, true, (126743/1000000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (621587/1000000)⟩⟩, ⟨.polynomial 54, [10], ⟨135, false, (693929/1000000)⟩⟩]
def state30 : List Endpoint := [⟨135, false, (693929/1000000)⟩, ⟨134, false, (621587/1000000)⟩, ⟨128, true, (126743/1000000)⟩, ⟨278, true, (16101/100000)⟩, ⟨268, true, (52327/500000)⟩, ⟨28, true, (105239/1000000)⟩, ⟨189, true, (19517/50000)⟩, ⟨149, true, (96211/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [91, 105, 116, 64, 118, 108, 1], ⟨136, false, (2681/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [92, 106, 117, 65, 20, 17], ⟨456, true, (103259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [93, 107, 118, 66, 114, 38, 99], ⟨167, true, (25697/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [93, 32, 117, 61, 113, 15, 97], ⟨179, true, (8309/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [93, 108, 38, 62, 58, 52, 47], ⟨357, true, (33917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [94, 109, 39, 63, 122, 112, 51], ⟨378, true, (9917/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [95, 110, 40, 64, 59, 37, 73], ⟨567, true, (37381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [96, 111, 41, 65, 59, 40, 49], ⟨578, true, (91717/500000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (91717/500000)⟩, ⟨567, true, (37381/250000)⟩, ⟨378, true, (9917/100000)⟩, ⟨357, true, (33917/200000)⟩, ⟨179, true, (8309/62500)⟩, ⟨167, true, (25697/250000)⟩, ⟨456, true, (103259/1000000)⟩, ⟨136, false, (2681/6250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [97, 112, 42, 66, 33, 12, 32], ⟨678, true, (122051/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [82, 2, 75, 123, 129, 57, 72], ⟨237, true, (977/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [95, 8, 41, 115, 117, 111, 57], ⟨368, true, (23899/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [26, 39, 73, 116, 95, 89], ⟨169, false, (513037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [84, 108, 73, 117, 131, 53, 124], ⟨16, true, (53149/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [97, 9, 117, 49, 97], ⟨127, false, (174819/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [98, 10, 118, 50, 30, 22, 112], ⟨457, true, (3058/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [99, 11, 119, 51, 47, 21], ⟨789, true, (108889/1000000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (108889/1000000)⟩, ⟨457, true, (3058/15625)⟩, ⟨127, false, (174819/500000)⟩, ⟨16, true, (53149/500000)⟩, ⟨169, false, (513037/1000000)⟩, ⟨368, true, (23899/250000)⟩, ⟨237, true, (977/10000)⟩, ⟨678, true, (122051/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨789, true, (108889/1000000)⟩, ⟨457, true, (3058/15625)⟩, ⟨127, false, (174819/500000)⟩, ⟨16, true, (53149/500000)⟩, ⟨169, false, (513037/1000000)⟩, ⟨368, true, (23899/250000)⟩, ⟨237, true, (977/10000)⟩, ⟨678, true, (122051/1000000)⟩, ⟨578, true, (91717/500000)⟩, ⟨567, true, (37381/250000)⟩, ⟨378, true, (9917/100000)⟩, ⟨357, true, (33917/200000)⟩, ⟨179, true, (8309/62500)⟩, ⟨167, true, (25697/250000)⟩, ⟨456, true, (103259/1000000)⟩, ⟨136, false, (2681/6250)⟩, ⟨135, false, (693929/1000000)⟩, ⟨134, false, (621587/1000000)⟩, ⟨128, true, (126743/1000000)⟩, ⟨278, true, (16101/100000)⟩, ⟨28, true, (105239/1000000)⟩, ⟨149, true, (96211/250000)⟩, ⟨378, false, (472003/1000000)⟩, ⟨349, true, (338167/1000000)⟩, ⟨125, true, (414281/1000000)⟩, ⟨249, true, (90123/250000)⟩, ⟨89, true, (203079/500000)⟩, ⟨48, true, (98071/250000)⟩, ⟨39, true, (398569/1000000)⟩, ⟨29, true, (196591/500000)⟩, ⟨25, true, (441709/1000000)⟩, ⟨178, true, (77557/500000)⟩, ⟨157, true, (2511/25000)⟩, ⟨146, true, (93051/1000000)⟩, ⟨257, true, (18527/125000)⟩, ⟨256, true, (147103/1000000)⟩, ⟨289, true, (198379/1000000)⟩, ⟨137, true, (82139/500000)⟩, ⟨127, true, (53/320)⟩, ⟨356, true, (115137/1000000)⟩, ⟨259, true, (118739/1000000)⟩, ⟨479, true, (161103/1000000)⟩, ⟨47, true, (75053/500000)⟩, ⟨359, true, (3641/31250)⟩, ⟨389, true, (22143/200000)⟩, ⟨235, true, (28159/250000)⟩, ⟨347, true, (168839/500000)⟩, ⟨247, true, (367397/1000000)⟩, ⟨56, true, (92587/250000)⟩, ⟨35, true, (57093/125000)⟩, ⟨34, true, (401929/1000000)⟩, ⟨24, true, (199361/500000)⟩, ⟨367, true, (75839/500000)⟩, ⟨347, false, (104957/200000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 29, 30, 33, 34, 36, 37, 38, 42, 43, 44, 45, 47, 48, 51, 52, 53, 54, 55, 56, 59, 62, 64, 66, 67, 69, 70, 71, 72, 76, 81, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [17, 33, 54, 83, 23, 21], ⟨469, true, (54101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,8, true⟩, [54, 78, 53, 84, 57, 23], ⟨368, false, (323903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 34, 80, 3, 99, 50, 5], ⟨67, true, (71167/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 35, 81, 4, 67, 20], ⟨347, false, (252843/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [65, 78, 80, 18, 55, 34, 24], ⟨26, true, (3546/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [66, 79, 81, 19, 55, 54, 103], ⟨36, true, (111479/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [67, 80, 82, 20, 96, 51, 94], ⟨236, true, (96793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [68, 81, 83, 21, 94, 31, 25], ⟨126, true, (59951/250000)⟩⟩]
def state33 : List Endpoint := [⟨126, true, (59951/250000)⟩, ⟨236, true, (96793/1000000)⟩, ⟨36, true, (111479/500000)⟩, ⟨26, true, (3546/15625)⟩, ⟨347, false, (252843/500000)⟩, ⟨67, true, (71167/500000)⟩, ⟨368, false, (323903/1000000)⟩, ⟨469, true, (54101/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [69, 82, 84, 22, 55, 42, 27], ⟨267, true, (38661/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [70, 83, 85, 23, 34, 49, 45], ⟨269, true, (2852/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [71, 84, 86, 24, 56, 21, 20], ⟨367, true, (158853/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [72, 85, 87, 25, 34, 54, 55], ⟨369, true, (77889/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [73, 86, 88, 26, 53, 85, 12], ⟨679, true, (21913/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [72, 25, 54, 91, 64, 113, 42], ⟨27, true, (42423/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [73, 26, 55, 92, 64, 113, 42], ⟨37, true, (106863/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 27, 56, 93, 42, 107, 41], ⟨78, true, (8509/40000)⟩⟩]
def state34 : List Endpoint := [⟨78, true, (8509/40000)⟩, ⟨37, true, (106863/500000)⟩, ⟨27, true, (42423/200000)⟩, ⟨679, true, (21913/200000)⟩, ⟨369, true, (77889/500000)⟩, ⟨367, true, (158853/1000000)⟩, ⟨269, true, (2852/15625)⟩, ⟨267, true, (38661/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [75, 28, 57, 94, 76, 74], ⟨478, false, (35737/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [76, 29, 58, 95, 76], ⟨479, false, (174819/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, true⟩, [22, 5, 30, 31, 81, 6], ⟨379, false, (33259/100000)⟩⟩, ⟨.polynomial 112, [34, 17], ⟨138, false, (503047/1000000)⟩⟩, ⟨.polynomial 0, [15, 117, 106], ⟨24, true, (25809/62500)⟩⟩, ⟨.polynomial 56, [7, 116, 55], ⟨25, true, (453331/1000000)⟩⟩, ⟨.polynomial 1, [16, 119, 105], ⟨34, true, (204479/500000)⟩⟩, ⟨.polynomial 58, [8, 118, 34], ⟨35, true, (476311/1000000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (476311/1000000)⟩, ⟨34, true, (204479/500000)⟩, ⟨25, true, (453331/1000000)⟩, ⟨24, true, (25809/62500)⟩, ⟨138, false, (503047/1000000)⟩, ⟨379, false, (33259/100000)⟩, ⟨479, false, (174819/500000)⟩, ⟨478, false, (35737/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [66, 119, 25], ⟨45, true, (219409/500000)⟩⟩, ⟨.polynomial 61, [120, 22, 34], ⟨56, true, (192429/500000)⟩⟩, ⟨.polynomial 62, [121, 10, 34], ⟨58, true, (489159/1000000)⟩⟩, ⟨.polynomial 93, [113, 62, 41], ⟨245, true, (171681/500000)⟩⟩, ⟨.polynomial 113, [114, 20, 61], ⟨124, true, (85171/200000)⟩⟩, ⟨.polynomial 64, [115, 20, 106], ⟨247, true, (75861/200000)⟩⟩, ⟨.polynomial 65, [116, 20, 29], ⟨249, true, (38373/100000)⟩⟩, ⟨.polynomial 2, [69, 116, 43], ⟨129, true, (391569/1000000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (391569/1000000)⟩, ⟨249, true, (38373/100000)⟩, ⟨247, true, (75861/200000)⟩, ⟨124, true, (85171/200000)⟩, ⟨245, true, (171681/500000)⟩, ⟨58, true, (489159/1000000)⟩, ⟨56, true, (192429/500000)⟩, ⟨45, true, (219409/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨129, true, (391569/1000000)⟩, ⟨249, true, (38373/100000)⟩, ⟨247, true, (75861/200000)⟩, ⟨124, true, (85171/200000)⟩, ⟨245, true, (171681/500000)⟩, ⟨58, true, (489159/1000000)⟩, ⟨56, true, (192429/500000)⟩, ⟨45, true, (219409/500000)⟩, ⟨35, true, (476311/1000000)⟩, ⟨34, true, (204479/500000)⟩, ⟨25, true, (453331/1000000)⟩, ⟨24, true, (25809/62500)⟩, ⟨138, false, (503047/1000000)⟩, ⟨379, false, (33259/100000)⟩, ⟨479, false, (174819/500000)⟩, ⟨478, false, (35737/62500)⟩, ⟨78, true, (8509/40000)⟩, ⟨37, true, (106863/500000)⟩, ⟨27, true, (42423/200000)⟩, ⟨679, true, (21913/200000)⟩, ⟨369, true, (77889/500000)⟩, ⟨367, true, (158853/1000000)⟩, ⟨267, true, (38661/200000)⟩, ⟨126, true, (59951/250000)⟩, ⟨236, true, (96793/1000000)⟩, ⟨26, true, (3546/15625)⟩, ⟨347, false, (252843/500000)⟩, ⟨469, true, (54101/500000)⟩, ⟨457, true, (3058/15625)⟩, ⟨127, false, (174819/500000)⟩, ⟨368, true, (23899/250000)⟩, ⟨237, true, (977/10000)⟩, ⟨678, true, (122051/1000000)⟩, ⟨578, true, (91717/500000)⟩, ⟨378, true, (9917/100000)⟩, ⟨357, true, (33917/200000)⟩, ⟨179, true, (8309/62500)⟩, ⟨167, true, (25697/250000)⟩, ⟨456, true, (103259/1000000)⟩, ⟨136, false, (2681/6250)⟩, ⟨135, false, (693929/1000000)⟩, ⟨134, false, (621587/1000000)⟩, ⟨128, true, (126743/1000000)⟩, ⟨278, true, (16101/100000)⟩, ⟨125, true, (414281/1000000)⟩, ⟨48, true, (98071/250000)⟩, ⟨178, true, (77557/500000)⟩, ⟨157, true, (2511/25000)⟩, ⟨146, true, (93051/1000000)⟩, ⟨289, true, (198379/1000000)⟩, ⟨137, true, (82139/500000)⟩, ⟨356, true, (115137/1000000)⟩, ⟨479, true, (161103/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 31, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 56, 59, 63, 64, 65, 68, 69, 71, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 95, [82, 51, 38], ⟨345, true, (77849/250000)⟩⟩, ⟨.polynomial 66, [83, 22, 77], ⟨347, true, (344853/1000000)⟩⟩, ⟨.polynomial 67, [84, 22, 29], ⟨349, true, (17849/50000)⟩⟩, ⟨.polynomial 114, [38, 53, 50], ⟨135, true, (434303/1000000)⟩⟩, ⟨.polynomial 68, [54, 83, 40], ⟨139, true, (195111/500000)⟩⟩, ⟨.polynomial 69, [33, 82, 52], ⟨145, true, (12161/31250)⟩⟩, ⟨.polynomial 96, [44, 81, 79], ⟨458, true, (289259/1000000)⟩⟩, ⟨.polynomial 97, [84, 59, 43], ⟨149, true, (387047/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (387047/1000000)⟩, ⟨458, true, (289259/1000000)⟩, ⟨145, true, (12161/31250)⟩, ⟨139, true, (195111/500000)⟩, ⟨135, true, (434303/1000000)⟩, ⟨349, true, (17849/50000)⟩, ⟨347, true, (344853/1000000)⟩, ⟨345, true, (77849/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 70, [84, 83, 40], ⟨478, true, (308051/1000000)⟩⟩, ⟨.polynomial 72, [56, 42, 55], ⟨158, true, (109747/250000)⟩⟩, ⟨.polynomial 115, [47, 46, 29], ⟨169, true, (345297/1000000)⟩⟩, ⟨.polynomial 116, [98, 92, 97, 94, 23], ⟨234, true, (11957/125000)⟩⟩, ⟨.polynomial 74, [99, 63, 36, 8, 51], ⟨235, true, (1537/12500)⟩⟩, ⟨.polynomial 98, [100, 33, 37, 8, 52], ⟨239, true, (4873/40000)⟩⟩, ⟨.polynomial 75, [10, 44, 65, 94, 53], ⟨358, true, (30437/250000)⟩⟩, ⟨.polynomial 76, [95, 35, 10, 45, 54], ⟨389, true, (3773/31250)⟩⟩]
def state38 : List Endpoint := [⟨389, true, (3773/31250)⟩, ⟨358, true, (30437/250000)⟩, ⟨239, true, (4873/40000)⟩, ⟨235, true, (1537/12500)⟩, ⟨234, true, (11957/125000)⟩, ⟨169, true, (345297/1000000)⟩, ⟨158, true, (109747/250000)⟩, ⟨478, true, (308051/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 99, [23, 101, 110, 20, 87], ⟨456, true, (6589/62500)⟩⟩, ⟨.polynomial 100, [99, 9, 14, 65, 58], ⟨469, true, (27837/250000)⟩⟩, ⟨.polynomial 77, [11, 92, 96, 8, 79], ⟨589, true, (58833/500000)⟩⟩, ⟨.polynomial 4, [116, 96, 109, 22, 48], ⟨14, true, (138009/1000000)⟩⟩, ⟨.polynomial 101, [38, 97, 110, 22, 49], ⟨47, true, (157311/1000000)⟩⟩, ⟨.polynomial 117, [23, 93, 105, 49, 35], ⟨257, true, (38237/250000)⟩⟩, ⟨.polynomial 118, [23, 94, 106, 100, 36], ⟨259, true, (25361/200000)⟩⟩, ⟨.polynomial 119, [20, 97, 18, 101, 81], ⟨359, true, (120729/1000000)⟩⟩]
def state39 : List Endpoint := [⟨359, true, (120729/1000000)⟩, ⟨259, true, (25361/200000)⟩, ⟨257, true, (38237/250000)⟩, ⟨47, true, (157311/1000000)⟩, ⟨14, true, (138009/1000000)⟩, ⟨589, true, (58833/500000)⟩, ⟨469, true, (27837/250000)⟩, ⟨456, true, (6589/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [97, 33, 54, 31, 9, 118, 91], ⟨356, true, (15157/125000)⟩⟩, ⟨.polynomial 6, [28, 117, 102, 35, 27, 118, 93], ⟨127, true, (84811/500000)⟩⟩, ⟨.polynomial 120, [69, 117, 75, 118, 110, 31, 96], ⟨789, true, (114369/1000000)⟩⟩, ⟨.polynomial 8, [110, 119, 104, 35, 25, 120, 95], ⟨137, true, (83941/500000)⟩⟩, ⟨.polynomial 102, [102, 7, 20, 120, 106, 118, 89], ⟨79, true, (102981/1000000)⟩⟩, ⟨.polynomial 121, [20, 53, 63, 114, 110, 51, 55], ⟨268, true, (7047/62500)⟩⟩, ⟨.polynomial 122, [19, 116, 50, 72, 25, 0, 69], ⟨289, true, (111729/500000)⟩⟩, ⟨.polynomial 103, [75, 61, 21, 55, 73, 6, 70], ⟨258, true, (227207/1000000)⟩⟩]
def state40 : List Endpoint := [⟨258, true, (227207/1000000)⟩, ⟨289, true, (111729/500000)⟩, ⟨268, true, (7047/62500)⟩, ⟨79, true, (102981/1000000)⟩, ⟨137, true, (83941/500000)⟩, ⟨789, true, (114369/1000000)⟩, ⟨127, true, (84811/500000)⟩, ⟨356, true, (15157/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 83, [19, 80, 7, 35, 56, 26, 73], ⟨256, true, (162079/1000000)⟩⟩, ⟨.polynomial 104, [57, 25, 53, 36, 19, 81, 74], ⟨269, true, (11577/62500)⟩⟩, ⟨.polynomial 105, [131, 16, 34, 128, 122, 119, 103], ⟨146, true, (19257/200000)⟩⟩, ⟨.polynomial 85, [132, 107, 35, 127, 123, 13, 104], ⟨157, true, (103007/1000000)⟩⟩, ⟨.polynomial 106, [29, 126, 41, 113, 81, 0, 104], ⟨178, true, (163479/1000000)⟩⟩, ⟨.polynomial 29, [46, 110, 44, 67, 45, 112, 100], ⟨68, true, (215919/1000000)⟩⟩, ⟨.polynomial 123, [26, 70, 40, 68, 69, 113, 64], ⟨268, true, (112759/1000000)⟩⟩, ⟨.polynomial 30, [33, 69, 35, 114, 122, 112, 102], ⟨168, true, (203381/1000000)⟩⟩]
def state41 : List Endpoint := [⟨168, true, (203381/1000000)⟩, ⟨268, true, (112759/1000000)⟩, ⟨68, true, (215919/1000000)⟩, ⟨178, true, (163479/1000000)⟩, ⟨157, true, (103007/1000000)⟩, ⟨146, true, (19257/200000)⟩, ⟨269, true, (11577/62500)⟩, ⟨256, true, (162079/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨168, true, (203381/1000000)⟩, ⟨268, true, (112759/1000000)⟩, ⟨68, true, (215919/1000000)⟩, ⟨178, true, (163479/1000000)⟩, ⟨157, true, (103007/1000000)⟩, ⟨146, true, (19257/200000)⟩, ⟨269, true, (11577/62500)⟩, ⟨256, true, (162079/1000000)⟩, ⟨258, true, (227207/1000000)⟩, ⟨289, true, (111729/500000)⟩, ⟨79, true, (102981/1000000)⟩, ⟨137, true, (83941/500000)⟩, ⟨789, true, (114369/1000000)⟩, ⟨127, true, (84811/500000)⟩, ⟨356, true, (15157/125000)⟩, ⟨359, true, (120729/1000000)⟩, ⟨259, true, (25361/200000)⟩, ⟨257, true, (38237/250000)⟩, ⟨47, true, (157311/1000000)⟩, ⟨14, true, (138009/1000000)⟩, ⟨589, true, (58833/500000)⟩, ⟨469, true, (27837/250000)⟩, ⟨456, true, (6589/62500)⟩, ⟨389, true, (3773/31250)⟩, ⟨358, true, (30437/250000)⟩, ⟨239, true, (4873/40000)⟩, ⟨235, true, (1537/12500)⟩, ⟨234, true, (11957/125000)⟩, ⟨478, true, (308051/1000000)⟩, ⟨149, true, (387047/1000000)⟩, ⟨145, true, (12161/31250)⟩, ⟨347, true, (344853/1000000)⟩, ⟨345, true, (77849/250000)⟩, ⟨247, true, (75861/200000)⟩, ⟨58, true, (489159/1000000)⟩, ⟨56, true, (192429/500000)⟩, ⟨35, true, (476311/1000000)⟩, ⟨34, true, (204479/500000)⟩, ⟨24, true, (25809/62500)⟩, ⟨379, false, (33259/100000)⟩, ⟨479, false, (174819/500000)⟩, ⟨478, false, (35737/62500)⟩, ⟨78, true, (8509/40000)⟩, ⟨37, true, (106863/500000)⟩, ⟨27, true, (42423/200000)⟩, ⟨369, true, (77889/500000)⟩, ⟨367, true, (158853/1000000)⟩, ⟨267, true, (38661/200000)⟩, ⟨126, true, (59951/250000)⟩, ⟨26, true, (3546/15625)⟩, ⟨347, false, (252843/500000)⟩, ⟨457, true, (3058/15625)⟩, ⟨127, false, (174819/500000)⟩, ⟨357, true, (33917/200000)⟩, ⟨179, true, (8309/62500)⟩, ⟨135, false, (693929/1000000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 38, 39, 42, 45, 46, 48, 49, 51, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 68, 69, 75, 76, 80, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 107, [76, 77, 29, 75, 80, 0, 64], ⟨689, true, (4417/40000)⟩⟩, ⟨.polynomial 124, [98, 75, 27, 11, 37, 86, 73], ⟨379, true, (23771/250000)⟩⟩, ⟨.polynomial 86, [34, 56, 32, 0, 86, 76, 57], ⟨479, true, (8493/50000)⟩⟩, ⟨.polynomial 32, [47, 95, 20], ⟨25, true, (458063/1000000)⟩⟩, ⟨.polynomial 33, [75, 14, 89], ⟨27, false, (379601/1000000)⟩⟩, ⟨.polynomial 33, [49, 15, 90], ⟨29, true, (12753/31250)⟩⟩, ⟨.polynomial 35, [49, 16, 4], ⟨39, true, (411791/1000000)⟩⟩, ⟨.polynomial 87, [25, 99, 58], ⟨45, true, (446023/1000000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (446023/1000000)⟩, ⟨39, true, (411791/1000000)⟩, ⟨29, true, (12753/31250)⟩, ⟨27, false, (379601/1000000)⟩, ⟨25, true, (458063/1000000)⟩, ⟨479, true, (8493/50000)⟩, ⟨379, true, (23771/250000)⟩, ⟨689, true, (4417/40000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [101, 10, 85], ⟨48, true, (401919/1000000)⟩⟩, ⟨.polynomial 37, [51, 19, 21], ⟨89, true, (17203/40000)⟩⟩, ⟨.polynomial 38, [96, 17, 32], ⟨245, true, (360503/1000000)⟩⟩, ⟨.polynomial 125, [97, 59, 16], ⟨124, true, (429089/1000000)⟩⟩, ⟨.polynomial 109, [69, 64, 91], ⟨124, false, (426819/500000)⟩⟩, ⟨.polynomial 40, [99, 19, 34], ⟨249, true, (19479/50000)⟩⟩, ⟨.polynomial 88, [31, 27, 18], ⟨125, true, (425577/1000000)⟩⟩, ⟨.polynomial 41, [28, 100, 69], ⟨129, true, (197783/500000)⟩⟩]
def state43 : List Endpoint := [⟨129, true, (197783/500000)⟩, ⟨125, true, (425577/1000000)⟩, ⟨249, true, (19479/50000)⟩, ⟨124, false, (426819/500000)⟩, ⟨124, true, (429089/1000000)⟩, ⟨245, true, (360503/1000000)⟩, ⟨89, true, (17203/40000)⟩, ⟨48, true, (401919/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 42, [99, 30, 38], ⟨345, true, (999/3125)⟩⟩, ⟨.polynomial 44, [100, 62, 38], ⟨349, true, (180063/500000)⟩⟩, ⟨.polynomial 110, [68, 76, 46], ⟨378, false, (89327/200000)⟩⟩, ⟨.polynomial 126, [72, 30, 23], ⟨135, true, (220237/500000)⟩⟩, ⟨.polynomial 45, [71, 99, 24], ⟨145, true, (391719/1000000)⟩⟩, ⟨.polynomial 46, [26, 98, 21], ⟨148, true, (196333/500000)⟩⟩, ⟨.polynomial 89, [101, 19, 76], ⟨149, true, (98951/250000)⟩⟩, ⟨.polynomial 47, [26, 77, 35], ⟨189, true, (51349/125000)⟩⟩]
def state44 : List Endpoint := [⟨189, true, (51349/125000)⟩, ⟨149, true, (98951/250000)⟩, ⟨148, true, (196333/500000)⟩, ⟨145, true, (391719/1000000)⟩, ⟨135, true, (220237/500000)⟩, ⟨378, false, (89327/200000)⟩, ⟨349, true, (180063/500000)⟩, ⟨345, true, (999/3125)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [62, 93], ⟨28, true, (1703/15625)⟩⟩, ⟨.polynomial 91, [58, 66], ⟨278, true, (167297/1000000)⟩⟩, ⟨.polynomial 92, [10, 85], ⟨128, true, (128761/1000000)⟩⟩, ⟨.polynomial 127, [54], ⟨123, true, (11957/125000)⟩⟩, ⟨.polynomial 53, [7], ⟨134, false, (608281/1000000)⟩⟩, ⟨.polynomial 54, [12], ⟨135, false, (2126/3125)⟩⟩, ⟨.polynomial 54, [10], ⟨345, false, (279763/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [104, 117, 124, 80, 6, 100], ⟨68, false, (535319/1000000)⟩⟩]
def state45 : List Endpoint := [⟨68, false, (535319/1000000)⟩, ⟨345, false, (279763/500000)⟩, ⟨135, false, (2126/3125)⟩, ⟨134, false, (608281/1000000)⟩, ⟨123, true, (11957/125000)⟩, ⟨128, true, (128761/1000000)⟩, ⟨278, true, (167297/1000000)⟩, ⟨28, true, (1703/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [105, 118, 125, 81, 127, 4, 3], ⟨136, false, (418883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [106, 119, 126, 82, 25, 22], ⟨456, true, (21741/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [107, 120, 127, 83, 125, 50, 114], ⟨569, true, (24389/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [108, 121, 128, 84, 125, 48, 114], ⟨167, true, (103327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [107, 121, 46, 80, 72, 62, 51], ⟨357, true, (178581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [108, 122, 47, 81, 131, 124, 60], ⟨378, true, (103221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [109, 123, 48, 82, 30, 27, 118], ⟨457, true, (1979/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [110, 124, 49, 83, 74, 46, 4], ⟨567, true, (155521/1000000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (155521/1000000)⟩, ⟨457, true, (1979/10000)⟩, ⟨378, true, (103221/1000000)⟩, ⟨357, true, (178581/1000000)⟩, ⟨167, true, (103327/1000000)⟩, ⟨569, true, (24389/250000)⟩, ⟨456, true, (21741/200000)⟩, ⟨136, false, (418883/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [111, 125, 50, 84, 74, 48, 60], ⟨578, true, (24661/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [112, 126, 51, 85, 43, 42, 40], ⟨678, true, (127887/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [112, 3, 134, 60, 130, 19, 118], ⟨179, true, (33453/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [110, 9, 50, 129, 130, 125, 67], ⟨368, true, (48437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [31, 49, 92, 130, 110, 105], ⟨169, false, (4103/8000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [102, 123, 92, 131, 141, 64, 135], ⟨16, true, (107573/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [112, 3, 131, 59, 112], ⟨127, false, (34877/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [113, 4, 132, 60, 36, 26, 127], ⟨457, true, (40691/200000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (40691/200000)⟩, ⟨127, false, (34877/100000)⟩, ⟨16, true, (107573/1000000)⟩, ⟨169, false, (4103/8000)⟩, ⟨368, true, (48437/500000)⟩, ⟨179, true, (33453/250000)⟩, ⟨678, true, (127887/1000000)⟩, ⟨578, true, (24661/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨457, true, (40691/200000)⟩, ⟨127, false, (34877/100000)⟩, ⟨16, true, (107573/1000000)⟩, ⟨169, false, (4103/8000)⟩, ⟨368, true, (48437/500000)⟩, ⟨179, true, (33453/250000)⟩, ⟨678, true, (127887/1000000)⟩, ⟨578, true, (24661/125000)⟩, ⟨567, true, (155521/1000000)⟩, ⟨378, true, (103221/1000000)⟩, ⟨357, true, (178581/1000000)⟩, ⟨167, true, (103327/1000000)⟩, ⟨136, false, (418883/1000000)⟩, ⟨68, false, (535319/1000000)⟩, ⟨345, false, (279763/500000)⟩, ⟨135, false, (2126/3125)⟩, ⟨134, false, (608281/1000000)⟩, ⟨123, true, (11957/125000)⟩, ⟨128, true, (128761/1000000)⟩, ⟨278, true, (167297/1000000)⟩, ⟨28, true, (1703/15625)⟩, ⟨189, true, (51349/125000)⟩, ⟨149, true, (98951/250000)⟩, ⟨148, true, (196333/500000)⟩, ⟨145, true, (391719/1000000)⟩, ⟨135, true, (220237/500000)⟩, ⟨378, false, (89327/200000)⟩, ⟨349, true, (180063/500000)⟩, ⟨345, true, (999/3125)⟩, ⟨125, true, (425577/1000000)⟩, ⟨249, true, (19479/50000)⟩, ⟨124, true, (429089/1000000)⟩, ⟨89, true, (17203/40000)⟩, ⟨48, true, (401919/1000000)⟩, ⟨39, true, (411791/1000000)⟩, ⟨29, true, (12753/31250)⟩, ⟨27, false, (379601/1000000)⟩, ⟨25, true, (458063/1000000)⟩, ⟨479, true, (8493/50000)⟩, ⟨379, true, (23771/250000)⟩, ⟨178, true, (163479/1000000)⟩, ⟨157, true, (103007/1000000)⟩, ⟨146, true, (19257/200000)⟩, ⟨256, true, (162079/1000000)⟩, ⟨289, true, (111729/500000)⟩, ⟨137, true, (83941/500000)⟩, ⟨127, true, (84811/500000)⟩, ⟨356, true, (15157/125000)⟩, ⟨359, true, (120729/1000000)⟩, ⟨259, true, (25361/200000)⟩, ⟨257, true, (38237/250000)⟩, ⟨47, true, (157311/1000000)⟩, ⟨389, true, (3773/31250)⟩, ⟨239, true, (4873/40000)⟩, ⟨235, true, (1537/12500)⟩, ⟨234, true, (11957/125000)⟩, ⟨347, true, (344853/1000000)⟩, ⟨247, true, (75861/200000)⟩, ⟨56, true, (192429/500000)⟩, ⟨35, true, (476311/1000000)⟩, ⟨34, true, (204479/500000)⟩, ⟨24, true, (25809/62500)⟩, ⟨379, false, (33259/100000)⟩, ⟨479, false, (174819/500000)⟩, ⟨367, true, (158853/1000000)⟩, ⟨347, false, (252843/500000)⟩, ⟨136, true, (110529/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 38, 39, 41, 42, 43, 44, 45, 46, 51, 52, 53, 55, 57, 59, 61, 62, 63, 64, 65, 66, 71, 73, 74, 75, 79, 81, 83, 84, 85, 86, 87, 88, 94, 98, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [76, 5, 95, 46, 44, 21], ⟨789, true, (118323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [17, 43, 67, 94, 29, 25], ⟨456, true, (27623/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [18, 44, 68, 95, 29, 24], ⟨469, true, (58759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [19, 45, 69, 96, 65, 66, 8], ⟨679, false, (10921/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,8, true⟩, [69, 92, 68, 97, 72, 30], ⟨368, false, (75603/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [79, 46, 94, 5, 108, 63, 7], ⟨67, true, (36327/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [80, 47, 95, 6, 20, 22], ⟨347, false, (98309/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [80, 92, 94, 5, 68, 44, 27], ⟨26, true, (117577/500000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (117577/500000)⟩, ⟨347, false, (98309/200000)⟩, ⟨67, true, (36327/250000)⟩, ⟨368, false, (75603/250000)⟩, ⟨679, false, (10921/40000)⟩, ⟨469, true, (58759/500000)⟩, ⟨456, true, (27623/250000)⟩, ⟨789, true, (118323/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [81, 93, 95, 6, 68, 67, 112], ⟨36, true, (228097/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [82, 94, 96, 7, 64, 63, 106], ⟨236, true, (99301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [83, 95, 97, 8, 41, 39, 28], ⟨126, true, (244127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [84, 96, 98, 9, 68, 61, 30], ⟨267, true, (199973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [85, 97, 99, 10, 42, 61, 56], ⟨269, true, (199757/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [86, 98, 100, 11, 107, 38, 104], ⟨136, true, (1401/6250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [87, 99, 101, 12, 70, 24, 23], ⟨367, true, (164463/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [88, 100, 102, 13, 42, 63, 67], ⟨369, true, (166981/1000000)⟩⟩]
def state49 : List Endpoint := [⟨369, true, (166981/1000000)⟩, ⟨367, true, (164463/1000000)⟩, ⟨136, true, (1401/6250)⟩, ⟨269, true, (199757/1000000)⟩, ⟨267, true, (199973/1000000)⟩, ⟨126, true, (244127/1000000)⟩, ⟨236, true, (99301/1000000)⟩, ⟨36, true, (228097/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [89, 101, 103, 14, 54, 100, 15], ⟨679, true, (113661/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [88, 22, 55, 106, 78, 123, 52], ⟨27, true, (54573/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [89, 23, 56, 107, 78, 123, 52], ⟨37, true, (217963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [90, 24, 57, 108, 52, 118, 51], ⟨78, true, (2741/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [91, 25, 58, 109, 92, 90], ⟨478, false, (570657/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [92, 26, 59, 110, 92], ⟨479, false, (34877/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [25, 5, 27, 33, 39, 12, 75], ⟨237, true, (101879/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, true⟩, [26, 6, 28, 34, 98, 7], ⟨379, false, (163699/500000)⟩⟩]
def state50 : List Endpoint := [⟨379, false, (163699/500000)⟩, ⟨237, true, (101879/1000000)⟩, ⟨479, false, (34877/100000)⟩, ⟨478, false, (570657/1000000)⟩, ⟨78, true, (2741/12500)⟩, ⟨37, true, (217963/1000000)⟩, ⟨27, true, (54573/250000)⟩, ⟨679, true, (113661/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨379, false, (163699/500000)⟩, ⟨237, true, (101879/1000000)⟩, ⟨479, false, (34877/100000)⟩, ⟨478, false, (570657/1000000)⟩, ⟨78, true, (2741/12500)⟩, ⟨37, true, (217963/1000000)⟩, ⟨27, true, (54573/250000)⟩, ⟨679, true, (113661/1000000)⟩, ⟨369, true, (166981/1000000)⟩, ⟨367, true, (164463/1000000)⟩, ⟨136, true, (1401/6250)⟩, ⟨269, true, (199757/1000000)⟩, ⟨267, true, (199973/1000000)⟩, ⟨126, true, (244127/1000000)⟩, ⟨236, true, (99301/1000000)⟩, ⟨36, true, (228097/1000000)⟩, ⟨26, true, (117577/500000)⟩, ⟨347, false, (98309/200000)⟩, ⟨67, true, (36327/250000)⟩, ⟨368, false, (75603/250000)⟩, ⟨679, false, (10921/40000)⟩, ⟨469, true, (58759/500000)⟩, ⟨456, true, (27623/250000)⟩, ⟨457, true, (40691/200000)⟩, ⟨127, false, (34877/100000)⟩, ⟨368, true, (48437/500000)⟩, ⟨179, true, (33453/250000)⟩, ⟨678, true, (127887/1000000)⟩, ⟨578, true, (24661/125000)⟩, ⟨567, true, (155521/1000000)⟩, ⟨378, true, (103221/1000000)⟩, ⟨357, true, (178581/1000000)⟩, ⟨167, true, (103327/1000000)⟩, ⟨136, false, (418883/1000000)⟩, ⟨68, false, (535319/1000000)⟩, ⟨345, false, (279763/500000)⟩, ⟨135, false, (2126/3125)⟩, ⟨134, false, (608281/1000000)⟩, ⟨123, true, (11957/125000)⟩, ⟨128, true, (128761/1000000)⟩, ⟨148, true, (196333/500000)⟩, ⟨48, true, (401919/1000000)⟩, ⟨27, false, (379601/1000000)⟩, ⟨479, true, (8493/50000)⟩, ⟨379, true, (23771/250000)⟩, ⟨178, true, (163479/1000000)⟩, ⟨157, true, (103007/1000000)⟩, ⟨146, true, (19257/200000)⟩, ⟨256, true, (162079/1000000)⟩, ⟨137, true, (83941/500000)⟩, ⟨127, true, (84811/500000)⟩, ⟨356, true, (15157/125000)⟩, ⟨257, true, (38237/250000)⟩, ⟨47, true, (157311/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 47, 57, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 74, 75, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 112, [33, 19], ⟨138, false, (15177/31250)⟩⟩, ⟨.polynomial 0, [17, 91, 84], ⟨24, true, (210577/500000)⟩⟩, ⟨.polynomial 56, [8, 91, 54], ⟨25, true, (5803/12500)⟩⟩, ⟨.polynomial 1, [18, 93, 83], ⟨34, true, (414097/1000000)⟩⟩, ⟨.polynomial 58, [9, 93, 35], ⟨35, true, (61193/125000)⟩⟩, ⟨.polynomial 60, [58, 94, 28], ⟨45, true, (226883/500000)⟩⟩, ⟨.polynomial 61, [95, 24, 35], ⟨56, true, (393829/1000000)⟩⟩, ⟨.polynomial 62, [96, 11, 35], ⟨58, true, (7962/15625)⟩⟩]
def state51 : List Endpoint := [⟨58, true, (7962/15625)⟩, ⟨56, true, (393829/1000000)⟩, ⟨45, true, (226883/500000)⟩, ⟨35, true, (61193/125000)⟩, ⟨34, true, (414097/1000000)⟩, ⟨25, true, (5803/12500)⟩, ⟨24, true, (210577/500000)⟩, ⟨138, false, (15177/31250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 93, [91, 56, 30], ⟨245, true, (365571/1000000)⟩⟩, ⟨.polynomial 113, [92, 22, 56], ⟨124, true, (108353/250000)⟩⟩, ⟨.polynomial 64, [93, 22, 85], ⟨247, true, (385973/1000000)⟩⟩, ⟨.polynomial 65, [94, 22, 32], ⟨249, true, (16411/40000)⟩⟩, ⟨.polynomial 2, [62, 94, 38], ⟨129, true, (198217/500000)⟩⟩, ⟨.polynomial 95, [93, 64, 35], ⟨345, true, (81187/250000)⟩⟩, ⟨.polynomial 66, [94, 23, 89], ⟨347, true, (350463/1000000)⟩⟩, ⟨.polynomial 66, [32, 24, 90], ⟨346, false, (117041/500000)⟩⟩]
def state52 : List Endpoint := [⟨346, false, (117041/500000)⟩, ⟨347, true, (350463/1000000)⟩, ⟨345, true, (81187/250000)⟩, ⟨129, true, (198217/500000)⟩, ⟨249, true, (16411/40000)⟩, ⟨247, true, (385973/1000000)⟩, ⟨124, true, (108353/250000)⟩, ⟨245, true, (365571/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 66, [33, 96, 91], ⟨367, false, (61109/200000)⟩⟩, ⟨.polynomial 67, [97, 25, 38], ⟨349, true, (377499/1000000)⟩⟩, ⟨.polynomial 114, [49, 67, 64], ⟨135, true, (44947/100000)⟩⟩, ⟨.polynomial 68, [68, 63, 45], ⟨139, true, (198389/500000)⟩⟩, ⟨.polynomial 69, [43, 96, 66], ⟨145, true, (199731/500000)⟩⟩, ⟨.polynomial 96, [43, 95, 93], ⟨458, true, (74123/250000)⟩⟩, ⟨.polynomial 97, [98, 65, 48], ⟨149, true, (6198/15625)⟩⟩, ⟨.polynomial 70, [98, 97, 50], ⟨478, true, (313887/1000000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (313887/1000000)⟩, ⟨149, true, (6198/15625)⟩, ⟨458, true, (74123/250000)⟩, ⟨145, true, (199731/500000)⟩, ⟨139, true, (198389/500000)⟩, ⟨135, true, (44947/100000)⟩, ⟨349, true, (377499/1000000)⟩, ⟨367, false, (61109/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 71, [70, 53, 56], ⟨156, true, (72371/200000)⟩⟩, ⟨.polynomial 72, [71, 53, 70], ⟨158, true, (231887/500000)⟩⟩, ⟨.polynomial 115, [58, 52, 33], ⟨169, true, (877/2500)⟩⟩, ⟨.polynomial 128, [25, 114, 120, 80, 69], ⟨14, true, (3543/25000)⟩⟩, ⟨.polynomial 116, [66, 107, 112, 109, 27], ⟨234, true, (99589/1000000)⟩⟩, ⟨.polynomial 74, [67, 80, 43, 10, 62], ⟨235, true, (134241/1000000)⟩⟩, ⟨.polynomial 98, [68, 38, 44, 10, 63], ⟨239, true, (4131/31250)⟩⟩, ⟨.polynomial 75, [12, 56, 82, 109, 64], ⟨358, true, (32717/250000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (32717/250000)⟩, ⟨239, true, (4131/31250)⟩, ⟨235, true, (134241/1000000)⟩, ⟨234, true, (99589/1000000)⟩, ⟨14, true, (3543/25000)⟩, ⟨169, true, (877/2500)⟩, ⟨158, true, (231887/500000)⟩, ⟨156, true, (72371/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [110, 40, 12, 57, 65], ⟨389, true, (64417/500000)⟩⟩, ⟨.polynomial 129, [19, 80, 113, 12, 70], ⟨456, true, (56239/500000)⟩⟩, ⟨.polynomial 100, [114, 11, 16, 81, 71], ⟨469, true, (120401/1000000)⟩⟩, ⟨.polynomial 77, [13, 108, 112, 9, 96], ⟨589, true, (3071/25000)⟩⟩, ⟨.polynomial 101, [42, 112, 123, 25, 60], ⟨47, true, (20141/125000)⟩⟩, ⟨.polynomial 117, [26, 108, 119, 60, 39], ⟨257, true, (157171/1000000)⟩⟩, ⟨.polynomial 118, [26, 109, 120, 115, 40], ⟨259, true, (67099/500000)⟩⟩, ⟨.polynomial 130, [21, 110, 83, 116, 41], ⟨359, true, (63007/500000)⟩⟩]
def state55 : List Endpoint := [⟨359, true, (63007/500000)⟩, ⟨259, true, (67099/500000)⟩, ⟨257, true, (157171/1000000)⟩, ⟨47, true, (20141/125000)⟩, ⟨589, true, (3071/25000)⟩, ⟨469, true, (120401/1000000)⟩, ⟨456, true, (56239/500000)⟩, ⟨389, true, (64417/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 80, [112, 36, 65, 34, 8, 130, 106], ⟨356, true, (25137/200000)⟩⟩, ⟨.polynomial 102, [114, 4, 18, 130, 118, 128, 102], ⟨79, true, (105153/1000000)⟩⟩, ⟨.polynomial 121, [18, 56, 72, 125, 121, 54, 59], ⟨268, true, (60387/500000)⟩⟩, ⟨.polynomial 81, [24, 0, 18, 127, 2, 82, 76], ⟨258, true, (124283/500000)⟩⟩, ⟨.polynomial 122, [17, 128, 52, 83, 24, 1, 77], ⟨289, true, (243613/1000000)⟩⟩, ⟨.polynomial 83, [15, 92, 4, 35, 59, 24, 82], ⟨256, true, (176013/1000000)⟩⟩, ⟨.polynomial 104, [60, 23, 54, 36, 15, 93, 83], ⟨269, true, (102329/500000)⟩⟩, ⟨.polynomial 131, [141, 121, 131, 137, 138, 130, 31], ⟨28, true, (22169/200000)⟩⟩]
def state56 : List Endpoint := [⟨28, true, (22169/200000)⟩, ⟨269, true, (102329/500000)⟩, ⟨256, true, (176013/1000000)⟩, ⟨289, true, (243613/1000000)⟩, ⟨258, true, (124283/500000)⟩, ⟨268, true, (60387/500000)⟩, ⟨79, true, (105153/1000000)⟩, ⟨356, true, (25137/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨28, true, (22169/200000)⟩, ⟨269, true, (102329/500000)⟩, ⟨256, true, (176013/1000000)⟩, ⟨289, true, (243613/1000000)⟩, ⟨258, true, (124283/500000)⟩, ⟨79, true, (105153/1000000)⟩, ⟨356, true, (25137/200000)⟩, ⟨359, true, (63007/500000)⟩, ⟨259, true, (67099/500000)⟩, ⟨257, true, (157171/1000000)⟩, ⟨47, true, (20141/125000)⟩, ⟨589, true, (3071/25000)⟩, ⟨469, true, (120401/1000000)⟩, ⟨456, true, (56239/500000)⟩, ⟨389, true, (64417/500000)⟩, ⟨358, true, (32717/250000)⟩, ⟨235, true, (134241/1000000)⟩, ⟨234, true, (99589/1000000)⟩, ⟨14, true, (3543/25000)⟩, ⟨478, true, (313887/1000000)⟩, ⟨149, true, (6198/15625)⟩, ⟨458, true, (74123/250000)⟩, ⟨145, true, (199731/500000)⟩, ⟨135, true, (44947/100000)⟩, ⟨367, false, (61109/200000)⟩, ⟨347, true, (350463/1000000)⟩, ⟨345, true, (81187/250000)⟩, ⟨129, true, (198217/500000)⟩, ⟨247, true, (385973/1000000)⟩, ⟨245, true, (365571/1000000)⟩, ⟨58, true, (7962/15625)⟩, ⟨56, true, (393829/1000000)⟩, ⟨45, true, (226883/500000)⟩, ⟨35, true, (61193/125000)⟩, ⟨34, true, (414097/1000000)⟩, ⟨25, true, (5803/12500)⟩, ⟨24, true, (210577/500000)⟩, ⟨379, false, (163699/500000)⟩, ⟨237, true, (101879/1000000)⟩, ⟨479, false, (34877/100000)⟩, ⟨478, false, (570657/1000000)⟩, ⟨78, true, (2741/12500)⟩, ⟨37, true, (217963/1000000)⟩, ⟨27, true, (54573/250000)⟩, ⟨369, true, (166981/1000000)⟩, ⟨367, true, (164463/1000000)⟩, ⟨136, true, (1401/6250)⟩, ⟨267, true, (199973/1000000)⟩, ⟨126, true, (244127/1000000)⟩, ⟨26, true, (117577/500000)⟩, ⟨347, false, (98309/200000)⟩, ⟨679, false, (10921/40000)⟩, ⟨457, true, (40691/200000)⟩, ⟨127, false, (34877/100000)⟩, ⟨368, true, (48437/500000)⟩, ⟨179, true, (33453/250000)⟩, ⟨678, true, (127887/1000000)⟩, ⟨578, true, (24661/125000)⟩, ⟨357, true, (178581/1000000)⟩, ⟨68, false, (535319/1000000)⟩, ⟨345, false, (279763/500000)⟩, ⟨135, false, (2126/3125)⟩, ⟨134, false, (608281/1000000)⟩, ⟨148, true, (196333/500000)⟩, ⟨48, true, (401919/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 64, 65, 68, 71, 72, 73, 74, 75, 76, 79, 82, 83, 84, 85, 88, 89, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 105, [104, 12, 27, 101, 96, 94, 79], ⟨146, true, (49267/500000)⟩⟩, ⟨.polynomial 85, [105, 83, 28, 101, 97, 10, 80], ⟨157, true, (4179/40000)⟩⟩, ⟨.polynomial 132, [38, 0, 31, 100, 37, 89, 80], ⟨127, true, (43903/250000)⟩⟩, ⟨.polynomial 133, [37, 1, 29, 101, 36, 90, 81], ⟨137, true, (43113/250000)⟩⟩, ⟨.polynomial 106, [25, 102, 34, 91, 68, 2, 82], ⟨178, true, (84749/500000)⟩⟩, ⟨.polynomial 29, [39, 88, 37, 59, 38, 90, 65], ⟨68, true, (228759/1000000)⟩⟩, ⟨.polynomial 123, [23, 62, 34, 60, 44, 91, 56], ⟨268, true, (121253/1000000)⟩⟩, ⟨.polynomial 30, [29, 61, 30, 92, 99, 90, 67], ⟨168, true, (214411/1000000)⟩⟩]
def state57 : List Endpoint := [⟨168, true, (214411/1000000)⟩, ⟨268, true, (121253/1000000)⟩, ⟨68, true, (228759/1000000)⟩, ⟨178, true, (84749/500000)⟩, ⟨137, true, (43113/250000)⟩, ⟨127, true, (43903/250000)⟩, ⟨157, true, (4179/40000)⟩, ⟨146, true, (49267/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 107, [92, 93, 28, 91, 96, 0, 80], ⟨689, true, (56881/500000)⟩⟩, ⟨.polynomial 124, [114, 91, 25, 14, 42, 102, 89], ⟨379, true, (49487/500000)⟩⟩, ⟨.polynomial 108, [14, 15, 40, 103, 10, 92, 90], ⟨789, true, (121501/1000000)⟩⟩, ⟨.polynomial 86, [37, 66, 33, 1, 103, 93, 72], ⟨479, true, (180007/1000000)⟩⟩, ⟨.polynomial 32, [55, 112, 21], ⟨25, true, (468463/1000000)⟩⟩, ⟨.polynomial 33, [92, 18, 106], ⟨27, false, (377429/1000000)⟩⟩, ⟨.polynomial 33, [57, 19, 107], ⟨29, true, (83289/200000)⟩⟩, ⟨.polynomial 35, [57, 20, 5], ⟨39, true, (42209/100000)⟩⟩]
def state58 : List Endpoint := [⟨39, true, (42209/100000)⟩, ⟨29, true, (83289/200000)⟩, ⟨27, false, (377429/1000000)⟩, ⟨25, true, (468463/1000000)⟩, ⟨479, true, (180007/1000000)⟩, ⟨789, true, (121501/1000000)⟩, ⟨379, true, (49487/500000)⟩, ⟨689, true, (56881/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 87, [26, 116, 68], ⟨45, true, (457583/1000000)⟩⟩, ⟨.polynomial 36, [118, 11, 102], ⟨48, true, (414759/1000000)⟩⟩, ⟨.polynomial 37, [59, 23, 7], ⟨89, true, (222967/500000)⟩⟩, ⟨.polynomial 38, [113, 21, 32], ⟨245, true, (381491/1000000)⟩⟩, ⟨.polynomial 125, [114, 68, 19], ⟨124, true, (435661/1000000)⟩⟩, ⟨.polynomial 109, [86, 74, 108], ⟨124, false, (85277/100000)⟩⟩, ⟨.polynomial 40, [116, 23, 34], ⟨249, true, (418059/1000000)⟩⟩, ⟨.polynomial 88, [32, 20, 21], ⟨125, true, (218629/500000)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (218629/500000)⟩, ⟨249, true, (418059/1000000)⟩, ⟨124, false, (85277/100000)⟩, ⟨124, true, (435661/1000000)⟩, ⟨245, true, (381491/1000000)⟩, ⟨89, true, (222967/500000)⟩, ⟨48, true, (414759/1000000)⟩, ⟨45, true, (457583/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 41, [21, 117, 79], ⟨129, true, (50303/125000)⟩⟩, ⟨.polynomial 42, [116, 31, 38], ⟨345, true, (331163/1000000)⟩⟩, ⟨.polynomial 134, [88, 92, 89], ⟨138, false, (92923/200000)⟩⟩, ⟨.polynomial 44, [118, 71, 39], ⟨349, true, (190191/500000)⟩⟩, ⟨.polynomial 110, [78, 94, 47], ⟨378, false, (213329/500000)⟩⟩, ⟨.polynomial 126, [87, 25, 27], ⟨135, true, (113877/250000)⟩⟩, ⟨.polynomial 45, [82, 117, 28], ⟨145, true, (40093/100000)⟩⟩, ⟨.polynomial 46, [30, 116, 23], ⟨148, true, (81189/200000)⟩⟩]
def state60 : List Endpoint := [⟨148, true, (81189/200000)⟩, ⟨145, true, (40093/100000)⟩, ⟨135, true, (113877/250000)⟩, ⟨378, false, (213329/500000)⟩, ⟨349, true, (190191/500000)⟩, ⟨138, false, (92923/200000)⟩, ⟨345, true, (331163/1000000)⟩, ⟨129, true, (50303/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [119, 20, 87], ⟨149, true, (406819/1000000)⟩⟩, ⟨.polynomial 135, [31, 90, 28], ⟨158, true, (471261/1000000)⟩⟩, ⟨.polynomial 47, [29, 89, 23], ⟨189, true, (424811/1000000)⟩⟩, ⟨.polynomial 136, [84, 94], ⟨28, true, (112101/1000000)⟩⟩, ⟨.polynomial 91, [64, 76], ⟨278, true, (85333/500000)⟩⟩, ⟨.polynomial 92, [12, 104], ⟨128, true, (65497/500000)⟩⟩, ⟨.polynomial 137, [62, 89], ⟨369, false, (208389/500000)⟩⟩, ⟨.polynomial 127, [56], ⟨123, true, (99589/1000000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (99589/1000000)⟩, ⟨369, false, (208389/500000)⟩, ⟨128, true, (65497/500000)⟩, ⟨278, true, (85333/500000)⟩, ⟨28, true, (112101/1000000)⟩, ⟨189, true, (424811/1000000)⟩, ⟨158, true, (471261/1000000)⟩, ⟨149, true, (406819/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨123, true, (99589/1000000)⟩, ⟨369, false, (208389/500000)⟩, ⟨128, true, (65497/500000)⟩, ⟨278, true, (85333/500000)⟩, ⟨28, true, (112101/1000000)⟩, ⟨189, true, (424811/1000000)⟩, ⟨158, true, (471261/1000000)⟩, ⟨149, true, (406819/1000000)⟩, ⟨148, true, (81189/200000)⟩, ⟨145, true, (40093/100000)⟩, ⟨135, true, (113877/250000)⟩, ⟨378, false, (213329/500000)⟩, ⟨349, true, (190191/500000)⟩, ⟨138, false, (92923/200000)⟩, ⟨345, true, (331163/1000000)⟩, ⟨125, true, (218629/500000)⟩, ⟨249, true, (418059/1000000)⟩, ⟨124, false, (85277/100000)⟩, ⟨124, true, (435661/1000000)⟩, ⟨245, true, (381491/1000000)⟩, ⟨89, true, (222967/500000)⟩, ⟨48, true, (414759/1000000)⟩, ⟨45, true, (457583/1000000)⟩, ⟨39, true, (42209/100000)⟩, ⟨29, true, (83289/200000)⟩, ⟨27, false, (377429/1000000)⟩, ⟨25, true, (468463/1000000)⟩, ⟨479, true, (180007/1000000)⟩, ⟨379, true, (49487/500000)⟩, ⟨689, true, (56881/500000)⟩, ⟨268, true, (121253/1000000)⟩, ⟨68, true, (228759/1000000)⟩, ⟨178, true, (84749/500000)⟩, ⟨137, true, (43113/250000)⟩, ⟨127, true, (43903/250000)⟩, ⟨157, true, (4179/40000)⟩, ⟨146, true, (49267/500000)⟩, ⟨256, true, (176013/1000000)⟩, ⟨289, true, (243613/1000000)⟩, ⟨258, true, (124283/500000)⟩, ⟨79, true, (105153/1000000)⟩, ⟨356, true, (25137/200000)⟩, ⟨359, true, (63007/500000)⟩, ⟨259, true, (67099/500000)⟩, ⟨257, true, (157171/1000000)⟩, ⟨47, true, (20141/125000)⟩, ⟨589, true, (3071/25000)⟩, ⟨389, true, (64417/500000)⟩, ⟨358, true, (32717/250000)⟩, ⟨235, true, (134241/1000000)⟩, ⟨234, true, (99589/1000000)⟩, ⟨14, true, (3543/25000)⟩, ⟨347, true, (350463/1000000)⟩, ⟨247, true, (385973/1000000)⟩, ⟨56, true, (393829/1000000)⟩, ⟨35, true, (61193/125000)⟩, ⟨34, true, (414097/1000000)⟩, ⟨24, true, (210577/500000)⟩, ⟨379, false, (163699/500000)⟩, ⟨479, false, (34877/100000)⟩, ⟨27, true, (54573/250000)⟩, ⟨367, true, (164463/1000000)⟩, ⟨136, true, (1401/6250)⟩, ⟨267, true, (199973/1000000)⟩, ⟨126, true, (244127/1000000)⟩, ⟨26, true, (117577/500000)⟩, ⟨347, false, (98309/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 65, 68, 71, 73, 74, 76, 77, 79, 83, 85, 86, 87, 88, 89, 90, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [9], ⟨134, false, (59907/100000)⟩⟩, ⟨.polynomial 54, [15], ⟨135, false, (668837/1000000)⟩⟩, ⟨.polynomial 54, [12], ⟨345, false, (136123/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [86, 99, 106, 68, 25, 22], ⟨456, true, (28273/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [87, 100, 107, 69, 105, 47, 94], ⟨569, true, (12319/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [88, 101, 108, 70, 105, 39, 94], ⟨167, true, (52067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [87, 101, 46, 66, 61, 55, 48], ⟨357, true, (93127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [88, 102, 47, 67, 111, 104, 54], ⟨378, true, (10659/100000)⟩⟩]
def state62 : List Endpoint := [⟨378, true, (10659/100000)⟩, ⟨357, true, (93127/500000)⟩, ⟨167, true, (52067/500000)⟩, ⟨569, true, (12319/125000)⟩, ⟨456, true, (28273/250000)⟩, ⟨345, false, (136123/250000)⟩, ⟨135, false, (668837/1000000)⟩, ⟨134, false, (59907/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [89, 103, 48, 68, 30, 27, 98], ⟨457, true, (51153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [90, 104, 49, 69, 63, 46, 4], ⟨567, true, (40103/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [91, 105, 50, 70, 41, 40, 39], ⟨678, true, (133711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [91, 2, 113, 56, 109, 18, 97], ⟨179, true, (135297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [89, 8, 49, 108, 109, 104, 60], ⟨368, true, (98103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [30, 49, 77, 109, 89, 84], ⟨169, false, (512811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [81, 102, 77, 110, 120, 65, 114], ⟨16, true, (109319/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [91, 3, 110, 49, 91], ⟨127, false, (69457/200000)⟩⟩]
def state63 : List Endpoint := [⟨127, false, (69457/200000)⟩, ⟨16, true, (109319/1000000)⟩, ⟨169, false, (512811/1000000)⟩, ⟨368, true, (98103/1000000)⟩, ⟨179, true, (135297/1000000)⟩, ⟨678, true, (133711/1000000)⟩, ⟨567, true, (40103/250000)⟩, ⟨457, true, (51153/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [92, 4, 111, 50, 35, 25, 106], ⟨457, true, (210567/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [93, 5, 112, 51, 56, 23, 63], ⟨578, true, (208689/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [94, 6, 113, 52, 56, 23], ⟨789, true, (125903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [18, 55, 81, 112, 18], ⟨136, false, (25471/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [19, 56, 82, 113, 34, 29], ⟨456, true, (116709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [20, 57, 83, 114, 33, 28], ⟨469, true, (125719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [21, 58, 84, 115, 20, 96], ⟨156, false, (530113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [22, 59, 85, 116, 81, 82, 11], ⟨679, false, (67527/250000)⟩⟩]
def state64 : List Endpoint := [⟨679, false, (67527/250000)⟩, ⟨156, false, (530113/1000000)⟩, ⟨469, true, (125719/1000000)⟩, ⟨456, true, (116709/1000000)⟩, ⟨136, false, (25471/62500)⟩, ⟨789, true, (125903/1000000)⟩, ⟨578, true, (208689/1000000)⟩, ⟨457, true, (210567/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,8, true⟩, [90, 112, 85, 117, 92, 35], ⟨368, false, (143247/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [99, 60, 114, 8, 128, 79, 10], ⟨67, true, (18447/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [100, 61, 115, 9, 23, 25], ⟨347, false, (240757/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [100, 112, 114, 6, 84, 53, 31], ⟨26, true, (240657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [101, 113, 115, 7, 84, 83, 132], ⟨36, true, (115823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [102, 114, 116, 8, 79, 78, 126], ⟨236, true, (639/6250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [103, 115, 117, 9, 48, 45, 32], ⟨126, true, (3891/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [104, 116, 118, 10, 84, 75, 34], ⟨267, true, (102323/500000)⟩⟩]
def state65 : List Endpoint := [⟨267, true, (102323/500000)⟩, ⟨126, true, (3891/15625)⟩, ⟨236, true, (639/6250)⟩, ⟨36, true, (115823/500000)⟩, ⟨26, true, (240657/1000000)⟩, ⟨347, false, (240757/500000)⟩, ⟨67, true, (18447/125000)⟩, ⟨368, false, (143247/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨267, true, (102323/500000)⟩, ⟨126, true, (3891/15625)⟩, ⟨236, true, (639/6250)⟩, ⟨36, true, (115823/500000)⟩, ⟨26, true, (240657/1000000)⟩, ⟨347, false, (240757/500000)⟩, ⟨67, true, (18447/125000)⟩, ⟨368, false, (143247/500000)⟩, ⟨679, false, (67527/250000)⟩, ⟨156, false, (530113/1000000)⟩, ⟨469, true, (125719/1000000)⟩, ⟨456, true, (116709/1000000)⟩, ⟨136, false, (25471/62500)⟩, ⟨789, true, (125903/1000000)⟩, ⟨578, true, (208689/1000000)⟩, ⟨457, true, (210567/1000000)⟩, ⟨127, false, (69457/200000)⟩, ⟨169, false, (512811/1000000)⟩, ⟨368, true, (98103/1000000)⟩, ⟨179, true, (135297/1000000)⟩, ⟨678, true, (133711/1000000)⟩, ⟨567, true, (40103/250000)⟩, ⟨378, true, (10659/100000)⟩, ⟨357, true, (93127/500000)⟩, ⟨167, true, (52067/500000)⟩, ⟨345, false, (136123/250000)⟩, ⟨135, false, (668837/1000000)⟩, ⟨134, false, (59907/100000)⟩, ⟨123, true, (99589/1000000)⟩, ⟨369, false, (208389/500000)⟩, ⟨148, true, (81189/200000)⟩, ⟨135, true, (113877/250000)⟩, ⟨349, true, (190191/500000)⟩, ⟨138, false, (92923/200000)⟩, ⟨249, true, (418059/1000000)⟩, ⟨89, true, (222967/500000)⟩, ⟨48, true, (414759/1000000)⟩, ⟨39, true, (42209/100000)⟩, ⟨29, true, (83289/200000)⟩, ⟨27, false, (377429/1000000)⟩, ⟨479, true, (180007/1000000)⟩, ⟨379, true, (49487/500000)⟩, ⟨178, true, (84749/500000)⟩, ⟨137, true, (43113/250000)⟩, ⟨127, true, (43903/250000)⟩, ⟨157, true, (4179/40000)⟩, ⟨146, true, (49267/500000)⟩, ⟨256, true, (176013/1000000)⟩, ⟨289, true, (243613/1000000)⟩, ⟨356, true, (25137/200000)⟩, ⟨359, true, (63007/500000)⟩, ⟨259, true, (67099/500000)⟩, ⟨257, true, (157171/1000000)⟩, ⟨47, true, (20141/125000)⟩, ⟨389, true, (64417/500000)⟩, ⟨235, true, (134241/1000000)⟩, ⟨347, true, (350463/1000000)⟩, ⟨34, true, (414097/1000000)⟩, ⟨24, true, (210577/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 40, 42, 44, 45, 48, 52, 53, 55, 56, 57, 59, 60, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 79, 81, 84, 88, 89, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [65, 77, 79, 11, 34, 51, 48], ⟨269, true, (107783/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [66, 78, 80, 12, 87, 32, 84], ⟨136, true, (28383/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [67, 79, 81, 13, 58, 25, 24], ⟨367, true, (21137/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [68, 80, 82, 14, 35, 53, 57], ⟨369, true, (1099/6250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [69, 81, 83, 15, 44, 80, 17], ⟨679, true, (58893/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [68, 24, 45, 86, 63, 103, 43], ⟨27, true, (222397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [69, 25, 46, 87, 63, 103, 43], ⟨37, true, (4433/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 26, 47, 88, 43, 98, 42], ⟨78, true, (112829/500000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (112829/500000)⟩, ⟨37, true, (4433/20000)⟩, ⟨27, true, (222397/1000000)⟩, ⟨679, true, (58893/500000)⟩, ⟨369, true, (1099/6250)⟩, ⟨367, true, (21137/125000)⟩, ⟨136, true, (28383/125000)⟩, ⟨269, true, (107783/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [71, 27, 48, 89, 93, 20, 37], ⟨367, false, (294059/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [72, 28, 49, 90, 73, 71], ⟨478, false, (284357/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [73, 29, 50, 91, 73], ⟨479, false, (69457/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [20, 35, 32, 56, 66, 39, 13], ⟨237, true, (53459/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, true⟩, [29, 7, 31, 36, 79, 8], ⟨379, false, (40181/125000)⟩⟩, ⟨.polynomial 0, [17, 108, 101], ⟨24, true, (426657/1000000)⟩⟩, ⟨.polynomial 56, [8, 108, 66], ⟨25, true, (59071/125000)⟩⟩, ⟨.polynomial 1, [18, 110, 100], ⟨34, true, (208823/500000)⟩⟩]
def state67 : List Endpoint := [⟨34, true, (208823/500000)⟩, ⟨25, true, (59071/125000)⟩, ⟨24, true, (426657/1000000)⟩, ⟨379, false, (40181/125000)⟩, ⟨237, true, (53459/500000)⟩, ⟨479, false, (69457/200000)⟩, ⟨478, false, (284357/500000)⟩, ⟨367, false, (294059/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 58, [9, 110, 39], ⟨35, true, (62613/125000)⟩⟩, ⟨.polynomial 60, [70, 111, 32], ⟨45, true, (92939/200000)⟩⟩, ⟨.polynomial 61, [112, 24, 39], ⟨56, true, (100247/250000)⟩⟩, ⟨.polynomial 62, [113, 11, 33], ⟨58, true, (527347/1000000)⟩⟩, ⟨.polynomial 93, [108, 67, 31], ⟨245, true, (192861/500000)⟩⟩, ⟨.polynomial 113, [109, 22, 67], ⟨124, true, (220279/500000)⟩⟩, ⟨.polynomial 64, [110, 22, 102], ⟨247, true, (195323/500000)⟩⟩, ⟨.polynomial 65, [111, 22, 33], ⟨249, true, (86857/200000)⟩⟩]
def state68 : List Endpoint := [⟨249, true, (86857/200000)⟩, ⟨247, true, (195323/500000)⟩, ⟨124, true, (220279/500000)⟩, ⟨245, true, (192861/500000)⟩, ⟨58, true, (527347/1000000)⟩, ⟨56, true, (100247/250000)⟩, ⟨45, true, (92939/200000)⟩, ⟨35, true, (62613/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 2, [68, 111, 43], ⟨129, true, (403909/1000000)⟩⟩, ⟨.polynomial 95, [110, 74, 36], ⟨345, true, (167697/500000)⟩⟩, ⟨.polynomial 66, [111, 23, 106], ⟨347, true, (44387/125000)⟩⟩, ⟨.polynomial 66, [32, 24, 107], ⟨346, false, (109709/500000)⟩⟩, ⟨.polynomial 67, [113, 24, 38], ⟨349, true, (394559/1000000)⟩⟩, ⟨.polynomial 114, [52, 72, 74], ⟨135, true, (463181/1000000)⟩⟩, ⟨.polynomial 68, [73, 71, 49], ⟨139, true, (406723/1000000)⟩⟩, ⟨.polynomial 69, [46, 112, 76], ⟨145, true, (204021/500000)⟩⟩]
def state69 : List Endpoint := [⟨145, true, (204021/500000)⟩, ⟨139, true, (406723/1000000)⟩, ⟨135, true, (463181/1000000)⟩, ⟨349, true, (394559/1000000)⟩, ⟨346, false, (109709/500000)⟩, ⟨347, true, (44387/125000)⟩, ⟨345, true, (167697/500000)⟩, ⟨129, true, (403909/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 96, [43, 111, 109], ⟨458, true, (302709/1000000)⟩⟩, ⟨.polynomial 97, [114, 73, 52], ⟨149, true, (25519/62500)⟩⟩, ⟨.polynomial 70, [114, 113, 54], ⟨478, true, (319711/1000000)⟩⟩, ⟨.polynomial 71, [80, 56, 59], ⟨156, true, (369021/1000000)⟩⟩, ⟨.polynomial 72, [81, 50, 78], ⟨158, true, (241331/500000)⟩⟩, ⟨.polynomial 115, [61, 56, 32], ⟨169, true, (357217/1000000)⟩⟩, ⟨.polynomial 128, [24, 130, 136, 91, 77], ⟨14, true, (2263/15625)⟩⟩, ⟨.polynomial 116, [67, 123, 128, 125, 72], ⟨234, true, (13111/125000)⟩⟩]
def state70 : List Endpoint := [⟨234, true, (13111/125000)⟩, ⟨14, true, (2263/15625)⟩, ⟨169, true, (357217/1000000)⟩, ⟨158, true, (241331/500000)⟩, ⟨156, true, (369021/1000000)⟩, ⟨478, true, (319711/1000000)⟩, ⟨149, true, (25519/62500)⟩, ⟨458, true, (302709/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨234, true, (13111/125000)⟩, ⟨14, true, (2263/15625)⟩, ⟨169, true, (357217/1000000)⟩, ⟨158, true, (241331/500000)⟩, ⟨156, true, (369021/1000000)⟩, ⟨478, true, (319711/1000000)⟩, ⟨149, true, (25519/62500)⟩, ⟨458, true, (302709/1000000)⟩, ⟨145, true, (204021/500000)⟩, ⟨139, true, (406723/1000000)⟩, ⟨135, true, (463181/1000000)⟩, ⟨349, true, (394559/1000000)⟩, ⟨346, false, (109709/500000)⟩, ⟨347, true, (44387/125000)⟩, ⟨345, true, (167697/500000)⟩, ⟨129, true, (403909/1000000)⟩, ⟨249, true, (86857/200000)⟩, ⟨247, true, (195323/500000)⟩, ⟨124, true, (220279/500000)⟩, ⟨245, true, (192861/500000)⟩, ⟨58, true, (527347/1000000)⟩, ⟨56, true, (100247/250000)⟩, ⟨45, true, (92939/200000)⟩, ⟨35, true, (62613/125000)⟩, ⟨34, true, (208823/500000)⟩, ⟨25, true, (59071/125000)⟩, ⟨24, true, (426657/1000000)⟩, ⟨379, false, (40181/125000)⟩, ⟨237, true, (53459/500000)⟩, ⟨479, false, (69457/200000)⟩, ⟨478, false, (284357/500000)⟩, ⟨367, false, (294059/1000000)⟩, ⟨78, true, (112829/500000)⟩, ⟨37, true, (4433/20000)⟩, ⟨27, true, (222397/1000000)⟩, ⟨369, true, (1099/6250)⟩, ⟨367, true, (21137/125000)⟩, ⟨136, true, (28383/125000)⟩, ⟨267, true, (102323/500000)⟩, ⟨126, true, (3891/15625)⟩, ⟨236, true, (639/6250)⟩, ⟨26, true, (240657/1000000)⟩, ⟨347, false, (240757/500000)⟩, ⟨368, false, (143247/500000)⟩, ⟨679, false, (67527/250000)⟩, ⟨136, false, (25471/62500)⟩, ⟨578, true, (208689/1000000)⟩, ⟨457, true, (210567/1000000)⟩, ⟨127, false, (69457/200000)⟩, ⟨368, true, (98103/1000000)⟩, ⟨179, true, (135297/1000000)⟩, ⟨678, true, (133711/1000000)⟩, ⟨567, true, (40103/250000)⟩, ⟨378, true, (10659/100000)⟩, ⟨357, true, (93127/500000)⟩, ⟨167, true, (52067/500000)⟩, ⟨345, false, (136123/250000)⟩, ⟨135, false, (668837/1000000)⟩, ⟨134, false, (59907/100000)⟩, ⟨123, true, (99589/1000000)⟩, ⟨148, true, (81189/200000)⟩, ⟨48, true, (414759/1000000)⟩, ⟨146, true, (49267/500000)⟩, ⟨356, true, (25137/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 47, 48, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 76, 86, 89, 99, 100, 101, 103, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 74, [59, 63, 40, 10, 45], ⟨235, true, (146913/1000000)⟩⟩, ⟨.polynomial 98, [60, 36, 41, 10, 46], ⟨239, true, (29001/200000)⟩⟩, ⟨.polynomial 75, [12, 51, 65, 87, 47], ⟨358, true, (140179/1000000)⟩⟩, ⟨.polynomial 76, [88, 38, 12, 52, 48], ⟨389, true, (69017/500000)⟩⟩, ⟨.polynomial 129, [18, 66, 91, 12, 62], ⟨456, true, (118509/1000000)⟩⟩, ⟨.polynomial 100, [92, 11, 16, 67, 63], ⟨469, true, (128281/1000000)⟩⟩, ⟨.polynomial 77, [13, 86, 90, 9, 75], ⟨589, true, (7931/62500)⟩⟩, ⟨.polynomial 138, [66, 67, 25, 92, 65], ⟨128, true, (33969/250000)⟩⟩]
def state71 : List Endpoint := [⟨128, true, (33969/250000)⟩, ⟨589, true, (7931/62500)⟩, ⟨469, true, (128281/1000000)⟩, ⟨456, true, (118509/1000000)⟩, ⟨389, true, (69017/500000)⟩, ⟨358, true, (140179/1000000)⟩, ⟨239, true, (29001/200000)⟩, ⟨235, true, (146913/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 101, [42, 91, 102, 25, 56], ⟨47, true, (164167/1000000)⟩⟩, ⟨.polynomial 117, [26, 87, 98, 56, 38], ⟨257, true, (160999/1000000)⟩⟩, ⟨.polynomial 139, [8, 60, 99, 19, 80], ⟨379, true, (99801/1000000)⟩⟩, ⟨.polynomial 118, [27, 89, 100, 95, 40], ⟨259, true, (70601/500000)⟩⟩, ⟨.polynomial 130, [23, 90, 1, 96, 41], ⟨359, true, (26477/200000)⟩⟩, ⟨.polynomial 80, [92, 37, 62, 35, 10, 110, 86], ⟨356, true, (64719/500000)⟩⟩, ⟨.polynomial 102, [94, 5, 20, 110, 98, 108, 83], ⟨79, true, (107523/1000000)⟩⟩, ⟨.polynomial 140, [60, 86, 25, 105, 1, 33, 19], ⟨234, false, (122689/250000)⟩⟩]
def state72 : List Endpoint := [⟨234, false, (122689/250000)⟩, ⟨79, true, (107523/1000000)⟩, ⟨356, true, (64719/500000)⟩, ⟨359, true, (26477/200000)⟩, ⟨259, true, (70601/500000)⟩, ⟨379, true, (99801/1000000)⟩, ⟨257, true, (160999/1000000)⟩, ⟨47, true, (164167/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 121, [21, 56, 69, 106, 102, 54, 58], ⟨268, true, (31999/250000)⟩⟩, ⟨.polynomial 81, [27, 0, 21, 108, 3, 9, 62], ⟨258, true, (272839/1000000)⟩⟩, ⟨.polynomial 122, [20, 109, 53, 10, 27, 1, 63], ⟨289, true, (66971/250000)⟩⟩, ⟨.polynomial 83, [18, 81, 5, 37, 59, 27, 77], ⟨256, true, (188991/1000000)⟩⟩, ⟨.polynomial 104, [60, 26, 55, 38, 18, 82, 78], ⟨269, true, (111423/500000)⟩⟩, ⟨.polynomial 131, [122, 102, 112, 118, 119, 111, 33], ⟨28, true, (118253/1000000)⟩⟩, ⟨.polynomial 105, [122, 16, 37, 119, 114, 112, 97], ⟨146, true, (20203/200000)⟩⟩, ⟨.polynomial 85, [123, 101, 38, 119, 115, 13, 98], ⟨157, true, (106301/1000000)⟩⟩]
def state73 : List Endpoint := [⟨157, true, (106301/1000000)⟩, ⟨146, true, (20203/200000)⟩, ⟨28, true, (118253/1000000)⟩, ⟨269, true, (111423/500000)⟩, ⟨256, true, (188991/1000000)⟩, ⟨289, true, (66971/250000)⟩, ⟨258, true, (272839/1000000)⟩, ⟨268, true, (31999/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 132, [50, 0, 43, 118, 49, 107, 98], ⟨127, true, (181413/1000000)⟩⟩, ⟨.polynomial 133, [49, 1, 39, 119, 48, 108, 99], ⟨137, true, (8853/50000)⟩⟩, ⟨.polynomial 106, [33, 120, 46, 109, 87, 2, 100], ⟨178, true, (87887/500000)⟩⟩, ⟨.polynomial 29, [51, 106, 49, 76, 50, 108, 83], ⟨68, true, (48123/200000)⟩⟩, ⟨.polynomial 123, [28, 79, 45, 77, 56, 109, 70], ⟨268, true, (64683/500000)⟩⟩, ⟨.polynomial 30, [37, 78, 39, 110, 117, 108, 85], ⟨168, true, (225121/1000000)⟩⟩, ⟨.polynomial 107, [110, 111, 36, 109, 114, 0, 99], ⟨689, true, (29343/250000)⟩⟩, ⟨.polynomial 124, [132, 109, 30, 16, 54, 120, 107], ⟨379, true, (102941/1000000)⟩⟩]
def state74 : List Endpoint := [⟨379, true, (102941/1000000)⟩, ⟨689, true, (29343/250000)⟩, ⟨168, true, (225121/1000000)⟩, ⟨268, true, (64683/500000)⟩, ⟨68, true, (48123/200000)⟩, ⟨178, true, (87887/500000)⟩, ⟨137, true, (8853/50000)⟩, ⟨127, true, (181413/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 108, [14, 17, 52, 121, 10, 110, 108], ⟨789, true, (32383/250000)⟩⟩, ⟨.polynomial 86, [47, 83, 41, 1, 121, 111, 90], ⟨479, true, (189661/1000000)⟩⟩, ⟨.polynomial 32, [68, 130, 24], ⟨25, true, (119099/250000)⟩⟩, ⟨.polynomial 33, [110, 20, 124], ⟨27, false, (375059/1000000)⟩⟩, ⟨.polynomial 33, [70, 21, 125], ⟨29, true, (10573/25000)⟩⟩, ⟨.polynomial 35, [70, 22, 5], ⟨39, true, (216057/500000)⟩⟩, ⟨.polynomial 87, [29, 134, 85], ⟨45, true, (233867/500000)⟩⟩, ⟨.polynomial 36, [136, 11, 120], ⟨48, true, (85323/200000)⟩⟩]
def state75 : List Endpoint := [⟨48, true, (85323/200000)⟩, ⟨45, true, (233867/500000)⟩, ⟨39, true, (216057/500000)⟩, ⟨29, true, (10573/25000)⟩, ⟨27, false, (375059/1000000)⟩, ⟨25, true, (119099/250000)⟩, ⟨479, true, (189661/1000000)⟩, ⟨789, true, (32383/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨48, true, (85323/200000)⟩, ⟨45, true, (233867/500000)⟩, ⟨39, true, (216057/500000)⟩, ⟨29, true, (10573/25000)⟩, ⟨27, false, (375059/1000000)⟩, ⟨25, true, (119099/250000)⟩, ⟨479, true, (189661/1000000)⟩, ⟨789, true, (32383/250000)⟩, ⟨379, true, (102941/1000000)⟩, ⟨689, true, (29343/250000)⟩, ⟨168, true, (225121/1000000)⟩, ⟨268, true, (64683/500000)⟩, ⟨68, true, (48123/200000)⟩, ⟨178, true, (87887/500000)⟩, ⟨137, true, (8853/50000)⟩, ⟨127, true, (181413/1000000)⟩, ⟨157, true, (106301/1000000)⟩, ⟨146, true, (20203/200000)⟩, ⟨28, true, (118253/1000000)⟩, ⟨269, true, (111423/500000)⟩, ⟨256, true, (188991/1000000)⟩, ⟨289, true, (66971/250000)⟩, ⟨258, true, (272839/1000000)⟩, ⟨234, false, (122689/250000)⟩, ⟨79, true, (107523/1000000)⟩, ⟨356, true, (64719/500000)⟩, ⟨359, true, (26477/200000)⟩, ⟨259, true, (70601/500000)⟩, ⟨257, true, (160999/1000000)⟩, ⟨47, true, (164167/1000000)⟩, ⟨128, true, (33969/250000)⟩, ⟨589, true, (7931/62500)⟩, ⟨469, true, (128281/1000000)⟩, ⟨456, true, (118509/1000000)⟩, ⟨389, true, (69017/500000)⟩, ⟨358, true, (140179/1000000)⟩, ⟨235, true, (146913/1000000)⟩, ⟨234, true, (13111/125000)⟩, ⟨14, true, (2263/15625)⟩, ⟨347, true, (44387/125000)⟩, ⟨247, true, (195323/500000)⟩, ⟨56, true, (100247/250000)⟩, ⟨35, true, (62613/125000)⟩, ⟨34, true, (208823/500000)⟩, ⟨24, true, (426657/1000000)⟩, ⟨379, false, (40181/125000)⟩, ⟨479, false, (69457/200000)⟩, ⟨478, false, (284357/500000)⟩, ⟨367, false, (294059/1000000)⟩, ⟨78, true, (112829/500000)⟩, ⟨27, true, (222397/1000000)⟩, ⟨369, true, (1099/6250)⟩, ⟨367, true, (21137/125000)⟩, ⟨136, true, (28383/125000)⟩, ⟨267, true, (102323/500000)⟩, ⟨126, true, (3891/15625)⟩, ⟨26, true, (240657/1000000)⟩, ⟨347, false, (240757/500000)⟩, ⟨368, false, (143247/500000)⟩, ⟨679, false, (67527/250000)⟩, ⟨578, true, (208689/1000000)⟩, ⟨457, true, (210567/1000000)⟩, ⟨179, true, (135297/1000000)⟩, ⟨567, true, (40103/250000)⟩, ⟨357, true, (93127/500000)⟩, ⟨167, true, (52067/500000)⟩, ⟨134, false, (59907/100000)⟩, ⟨148, true, (81189/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 53, 57, 61, 63, 64, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 90, 92, 94, 95, 98, 100, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 37, [49, 24, 7], ⟨89, true, (462713/1000000)⟩⟩, ⟨.polynomial 38, [95, 21, 34], ⟨245, true, (801/2000)⟩⟩, ⟨.polynomial 125, [96, 57, 19], ⟨124, true, (443039/1000000)⟩⟩, ⟨.polynomial 40, [97, 22, 35], ⟨249, true, (444127/1000000)⟩⟩, ⟨.polynomial 88, [32, 19, 20], ⟨125, true, (448713/1000000)⟩⟩, ⟨.polynomial 42, [96, 30, 38], ⟨345, true, (340947/1000000)⟩⟩, ⟨.polynomial 134, [72, 75, 73], ⟨138, false, (3537/8000)⟩⟩, ⟨.polynomial 44, [98, 58, 39], ⟨349, true, (397121/1000000)⟩⟩]
def state76 : List Endpoint := [⟨349, true, (397121/1000000)⟩, ⟨138, false, (3537/8000)⟩, ⟨345, true, (340947/1000000)⟩, ⟨125, true, (448713/1000000)⟩, ⟨249, true, (444127/1000000)⟩, ⟨124, true, (443039/1000000)⟩, ⟨245, true, (801/2000)⟩, ⟨89, true, (462713/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 126, [72, 22, 24], ⟨135, true, (93923/200000)⟩⟩, ⟨.polynomial 45, [70, 96, 25], ⟨145, true, (102467/250000)⟩⟩, ⟨.polynomial 46, [27, 95, 20], ⟨148, true, (6549/15625)⟩⟩, ⟨.polynomial 89, [98, 17, 73], ⟨149, true, (208979/500000)⟩⟩, ⟨.polynomial 141, [28, 75, 77], ⟨156, true, (370847/1000000)⟩⟩, ⟨.polynomial 135, [29, 73, 26], ⟨158, true, (122691/250000)⟩⟩, ⟨.polynomial 47, [27, 76, 21], ⟨189, true, (440603/1000000)⟩⟩, ⟨.polynomial 91, [55, 62], ⟨278, true, (6939/40000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (6939/40000)⟩, ⟨189, true, (440603/1000000)⟩, ⟨158, true, (122691/250000)⟩, ⟨156, true, (370847/1000000)⟩, ⟨149, true, (208979/500000)⟩, ⟨148, true, (6549/15625)⟩, ⟨145, true, (102467/250000)⟩, ⟨135, true, (93923/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 137, [64, 75], ⟨369, false, (99889/250000)⟩⟩, ⟨.polynomial 142, [65, 75], ⟨378, false, (204223/500000)⟩⟩, ⟨.polynomial 127, [55], ⟨123, true, (13111/125000)⟩⟩, ⟨.polynomial 53, [9], ⟨134, false, (147533/250000)⟩⟩, ⟨.polynomial 54, [14], ⟨135, false, (659053/1000000)⟩⟩, ⟨.polynomial 54, [12], ⟨345, false, (106077/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [103, 116, 123, 78, 120, 37, 109], ⟨167, true, (26229/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [102, 116, 47, 73, 65, 59, 49], ⟨357, true, (97321/500000)⟩⟩]
def state78 : List Endpoint := [⟨357, true, (97321/500000)⟩, ⟨167, true, (26229/250000)⟩, ⟨345, false, (106077/200000)⟩, ⟨135, false, (659053/1000000)⟩, ⟨134, false, (147533/250000)⟩, ⟨123, true, (13111/125000)⟩, ⟨378, false, (204223/500000)⟩, ⟨369, false, (99889/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [103, 117, 48, 74, 126, 119, 58], ⟨378, true, (69/625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [104, 118, 49, 75, 26, 23, 113], ⟨457, true, (210991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [105, 119, 50, 76, 38, 37, 35], ⟨678, true, (5581/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [105, 1, 127, 56, 123, 15, 111], ⟨179, true, (68399/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [103, 61, 48, 122, 123, 118, 63], ⟨368, true, (49679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [97, 115, 83, 123, 56, 117, 111], ⟨569, true, (25127/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [104, 2, 123, 45, 28, 20, 118], ⟨457, true, (217281/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [105, 3, 124, 46, 51, 18, 1], ⟨567, true, (165217/1000000)⟩⟩]
def state79 : List Endpoint := [⟨567, true, (165217/1000000)⟩, ⟨457, true, (217281/1000000)⟩, ⟨569, true, (25127/250000)⟩, ⟨368, true, (49679/500000)⟩, ⟨179, true, (68399/500000)⟩, ⟨678, true, (5581/40000)⟩, ⟨457, true, (210991/1000000)⟩, ⟨378, true, (69/625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨567, true, (165217/1000000)⟩, ⟨457, true, (217281/1000000)⟩, ⟨368, true, (49679/500000)⟩, ⟨179, true, (68399/500000)⟩, ⟨678, true, (5581/40000)⟩, ⟨378, true, (69/625)⟩, ⟨357, true, (97321/500000)⟩, ⟨167, true, (26229/250000)⟩, ⟨345, false, (106077/200000)⟩, ⟨135, false, (659053/1000000)⟩, ⟨134, false, (147533/250000)⟩, ⟨123, true, (13111/125000)⟩, ⟨378, false, (204223/500000)⟩, ⟨369, false, (99889/250000)⟩, ⟨278, true, (6939/40000)⟩, ⟨189, true, (440603/1000000)⟩, ⟨158, true, (122691/250000)⟩, ⟨149, true, (208979/500000)⟩, ⟨148, true, (6549/15625)⟩, ⟨145, true, (102467/250000)⟩, ⟨135, true, (93923/200000)⟩, ⟨349, true, (397121/1000000)⟩, ⟨138, false, (3537/8000)⟩, ⟨345, true, (340947/1000000)⟩, ⟨125, true, (448713/1000000)⟩, ⟨249, true, (444127/1000000)⟩, ⟨124, true, (443039/1000000)⟩, ⟨89, true, (462713/1000000)⟩, ⟨48, true, (85323/200000)⟩, ⟨39, true, (216057/500000)⟩, ⟨29, true, (10573/25000)⟩, ⟨27, false, (375059/1000000)⟩, ⟨25, true, (119099/250000)⟩, ⟨479, true, (189661/1000000)⟩, ⟨379, true, (102941/1000000)⟩, ⟨178, true, (87887/500000)⟩, ⟨137, true, (8853/50000)⟩, ⟨127, true, (181413/1000000)⟩, ⟨157, true, (106301/1000000)⟩, ⟨146, true, (20203/200000)⟩, ⟨28, true, (118253/1000000)⟩, ⟨256, true, (188991/1000000)⟩, ⟨289, true, (66971/250000)⟩, ⟨258, true, (272839/1000000)⟩, ⟨234, false, (122689/250000)⟩, ⟨79, true, (107523/1000000)⟩, ⟨356, true, (64719/500000)⟩, ⟨359, true, (26477/200000)⟩, ⟨259, true, (70601/500000)⟩, ⟨257, true, (160999/1000000)⟩, ⟨47, true, (164167/1000000)⟩, ⟨128, true, (33969/250000)⟩, ⟨589, true, (7931/62500)⟩, ⟨389, true, (69017/500000)⟩, ⟨235, true, (146913/1000000)⟩, ⟨234, true, (13111/125000)⟩, ⟨14, true, (2263/15625)⟩, ⟨347, true, (44387/125000)⟩, ⟨247, true, (195323/500000)⟩, ⟨56, true, (100247/250000)⟩, ⟨35, true, (62613/125000)⟩, ⟨34, true, (208823/500000)⟩, ⟨24, true, (426657/1000000)⟩, ⟨379, false, (40181/125000)⟩, ⟨479, false, (69457/200000)⟩, ⟨367, true, (21137/125000)⟩, ⟨136, true, (28383/125000)⟩, ⟨347, false, (240757/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 40, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 84, 85, 89, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [74, 3, 93, 37, 43, 16, 52], ⟨578, true, (110187/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [75, 4, 94, 38, 43, 16], ⟨789, true, (67429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [12, 41, 68, 93, 10, 22], ⟨356, false, (141003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [13, 42, 69, 94, 13], ⟨136, false, (396117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [14, 43, 70, 95, 27, 23], ⟨456, true, (15369/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [15, 44, 71, 96, 26, 22], ⟨469, true, (133843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [16, 45, 72, 97, 15, 79], ⟨156, false, (20923/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [17, 46, 73, 98, 70, 71, 10], ⟨679, false, (10663/40000)⟩⟩]
def state80 : List Endpoint := [⟨679, false, (10663/40000)⟩, ⟨156, false, (20923/40000)⟩, ⟨469, true, (133843/1000000)⟩, ⟨456, true, (15369/125000)⟩, ⟨136, false, (396117/1000000)⟩, ⟨356, false, (141003/500000)⟩, ⟨789, true, (67429/500000)⟩, ⟨578, true, (110187/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [75, 94, 73, 99, 111, 64, 106], ⟨16, true, (55601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,8, true⟩, [76, 95, 74, 100, 78, 21], ⟨368, false, (54713/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [83, 48, 97, 11, 111, 69, 1], ⟨67, true, (74817/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [84, 49, 98, 12, 19, 21], ⟨347, false, (471491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [84, 95, 97, 7, 74, 44, 52], ⟨26, true, (61757/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [85, 96, 98, 8, 74, 73, 115], ⟨36, true, (117263/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [86, 97, 99, 9, 69, 68, 109], ⟨236, true, (6607/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [87, 98, 100, 10, 41, 39, 66], ⟨126, true, (127829/500000)⟩⟩]
def state81 : List Endpoint := [⟨126, true, (127829/500000)⟩, ⟨236, true, (6607/62500)⟩, ⟨36, true, (117263/500000)⟩, ⟨26, true, (61757/250000)⟩, ⟨347, false, (471491/1000000)⟩, ⟨67, true, (74817/500000)⟩, ⟨368, false, (54713/200000)⟩, ⟨16, true, (55601/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [88, 99, 101, 11, 74, 65, 30], ⟨267, true, (26069/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [89, 100, 102, 12, 42, 65, 59], ⟨269, true, (232083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [90, 101, 103, 13, 110, 38, 107], ⟨136, true, (22979/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [91, 102, 104, 14, 76, 25, 24], ⟨367, true, (3479/20000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [92, 103, 105, 15, 41, 67, 73], ⟨369, true, (92487/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [93, 104, 106, 16, 54, 103, 19], ⟨679, true, (61183/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [93, 25, 55, 109, 84, 126, 52], ⟨27, true, (112803/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [94, 26, 56, 110, 84, 126, 52], ⟨37, true, (4499/20000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (4499/20000)⟩, ⟨27, true, (112803/500000)⟩, ⟨679, true, (61183/500000)⟩, ⟨369, true, (92487/500000)⟩, ⟨367, true, (3479/20000)⟩, ⟨136, true, (22979/100000)⟩, ⟨269, true, (232083/1000000)⟩, ⟨267, true, (26069/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨37, true, (4499/20000)⟩, ⟨27, true, (112803/500000)⟩, ⟨679, true, (61183/500000)⟩, ⟨369, true, (92487/500000)⟩, ⟨367, true, (3479/20000)⟩, ⟨136, true, (22979/100000)⟩, ⟨269, true, (232083/1000000)⟩, ⟨267, true, (26069/125000)⟩, ⟨126, true, (127829/500000)⟩, ⟨236, true, (6607/62500)⟩, ⟨36, true, (117263/500000)⟩, ⟨26, true, (61757/250000)⟩, ⟨347, false, (471491/1000000)⟩, ⟨67, true, (74817/500000)⟩, ⟨368, false, (54713/200000)⟩, ⟨679, false, (10663/40000)⟩, ⟨156, false, (20923/40000)⟩, ⟨469, true, (133843/1000000)⟩, ⟨456, true, (15369/125000)⟩, ⟨136, false, (396117/1000000)⟩, ⟨356, false, (141003/500000)⟩, ⟨789, true, (67429/500000)⟩, ⟨578, true, (110187/500000)⟩, ⟨567, true, (165217/1000000)⟩, ⟨457, true, (217281/1000000)⟩, ⟨368, true, (49679/500000)⟩, ⟨179, true, (68399/500000)⟩, ⟨678, true, (5581/40000)⟩, ⟨378, true, (69/625)⟩, ⟨357, true, (97321/500000)⟩, ⟨167, true, (26229/250000)⟩, ⟨345, false, (106077/200000)⟩, ⟨135, false, (659053/1000000)⟩, ⟨134, false, (147533/250000)⟩, ⟨123, true, (13111/125000)⟩, ⟨369, false, (99889/250000)⟩, ⟨148, true, (6549/15625)⟩, ⟨138, false, (3537/8000)⟩, ⟨89, true, (462713/1000000)⟩, ⟨48, true, (85323/200000)⟩, ⟨27, false, (375059/1000000)⟩, ⟨479, true, (189661/1000000)⟩, ⟨379, true, (102941/1000000)⟩, ⟨178, true, (87887/500000)⟩, ⟨137, true, (8853/50000)⟩, ⟨127, true, (181413/1000000)⟩, ⟨157, true, (106301/1000000)⟩, ⟨146, true, (20203/200000)⟩, ⟨28, true, (118253/1000000)⟩, ⟨256, true, (188991/1000000)⟩, ⟨234, false, (122689/250000)⟩, ⟨79, true, (107523/1000000)⟩, ⟨356, true, (64719/500000)⟩, ⟨257, true, (160999/1000000)⟩, ⟨47, true, (164167/1000000)⟩, ⟨235, true, (146913/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 42, 46, 51, 52, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 73, 74, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 26, 41, 75, 39, 84, 38], ⟨78, true, (116013/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [60, 27, 42, 76, 79, 20, 36], ⟨367, false, (140679/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [61, 28, 43, 77, 61], ⟨479, false, (43223/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [19, 33, 26, 49, 58, 37, 12], ⟨237, true, (28371/250000)⟩⟩, ⟨.polynomial 0, [15, 92, 85], ⟨24, true, (108257/250000)⟩⟩, ⟨.polynomial 56, [6, 92, 58], ⟨25, true, (95921/200000)⟩⟩, ⟨.polynomial 57, [7, 57, 86], ⟨29, true, (426129/1000000)⟩⟩, ⟨.polynomial 1, [17, 95, 85], ⟨34, true, (210263/500000)⟩⟩]
def state83 : List Endpoint := [⟨34, true, (210263/500000)⟩, ⟨29, true, (426129/1000000)⟩, ⟨25, true, (95921/200000)⟩, ⟨24, true, (108257/250000)⟩, ⟨237, true, (28371/250000)⟩, ⟨479, false, (43223/125000)⟩, ⟨367, false, (140679/500000)⟩, ⟨78, true, (116013/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 58, [8, 95, 37], ⟨35, true, (32037/62500)⟩⟩, ⟨.polynomial 60, [63, 96, 33], ⟨45, true, (29653/62500)⟩⟩, ⟨.polynomial 61, [97, 23, 33], ⟨56, true, (407851/1000000)⟩⟩, ⟨.polynomial 62, [98, 10, 33], ⟨58, true, (2727/5000)⟩⟩, ⟨.polynomial 63, [11, 63, 33], ⟨89, true, (474407/1000000)⟩⟩, ⟨.polynomial 93, [94, 62, 31], ⟨245, true, (404943/1000000)⟩⟩, ⟨.polynomial 113, [95, 22, 61], ⟨124, true, (449673/1000000)⟩⟩, ⟨.polynomial 64, [96, 22, 89], ⟨247, true, (49319/125000)⟩⟩]
def state84 : List Endpoint := [⟨247, true, (49319/125000)⟩, ⟨124, true, (449673/1000000)⟩, ⟨245, true, (404943/1000000)⟩, ⟨89, true, (474407/1000000)⟩, ⟨58, true, (2727/5000)⟩, ⟨56, true, (407851/1000000)⟩, ⟨45, true, (29653/62500)⟩, ⟨35, true, (32037/62500)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 65, [97, 22, 33], ⟨249, true, (229463/500000)⟩⟩, ⟨.polynomial 2, [62, 97, 43], ⟨129, true, (411211/1000000)⟩⟩, ⟨.polynomial 95, [96, 70, 36], ⟨345, true, (34539/100000)⟩⟩, ⟨.polynomial 66, [97, 23, 93], ⟨347, true, (7199/20000)⟩⟩, ⟨.polynomial 66, [32, 24, 94], ⟨346, false, (204541/1000000)⟩⟩, ⟨.polynomial 67, [99, 24, 38], ⟨349, true, (411817/1000000)⟩⟩, ⟨.polynomial 114, [51, 66, 68], ⟨135, true, (478003/1000000)⟩⟩, ⟨.polynomial 68, [67, 65, 49], ⟨139, true, (416799/1000000)⟩⟩]
def state85 : List Endpoint := [⟨139, true, (416799/1000000)⟩, ⟨135, true, (478003/1000000)⟩, ⟨349, true, (411817/1000000)⟩, ⟨346, false, (204541/1000000)⟩, ⟨347, true, (7199/20000)⟩, ⟨345, true, (34539/100000)⟩, ⟨129, true, (411211/1000000)⟩, ⟨249, true, (229463/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 69, [48, 99, 70], ⟨145, true, (208291/500000)⟩⟩, ⟨.polynomial 96, [43, 98, 96], ⟨458, true, (38619/125000)⟩⟩, ⟨.polynomial 97, [101, 67, 52], ⟨149, true, (419459/1000000)⟩⟩, ⟨.polynomial 70, [101, 100, 54], ⟨478, true, (13021/40000)⟩⟩, ⟨.polynomial 71, [74, 51, 58], ⟨156, true, (188217/500000)⟩⟩, ⟨.polynomial 72, [75, 51, 72], ⟨158, true, (502449/1000000)⟩⟩, ⟨.polynomial 115, [60, 56, 32], ⟨169, true, (4551/12500)⟩⟩, ⟨.polynomial 128, [26, 116, 121, 85, 71], ⟨14, true, (148081/1000000)⟩⟩]
def state86 : List Endpoint := [⟨14, true, (148081/1000000)⟩, ⟨169, true, (4551/12500)⟩, ⟨158, true, (502449/1000000)⟩, ⟨156, true, (188217/500000)⟩, ⟨478, true, (13021/40000)⟩, ⟨149, true, (419459/1000000)⟩, ⟨458, true, (38619/125000)⟩, ⟨145, true, (208291/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 143, [122, 19, 80, 115, 99], ⟨18, true, (95759/1000000)⟩⟩, ⟨.polynomial 144, [124, 110, 25, 115, 83], ⟨38, true, (48657/500000)⟩⟩, ⟨.polynomial 116, [68, 111, 116, 113, 71], ⟨234, true, (55669/500000)⟩⟩, ⟨.polynomial 116, [69, 112, 117, 114, 85], ⟨138, true, (20061/200000)⟩⟩, ⟨.polynomial 74, [70, 88, 45, 13, 55], ⟨235, true, (80919/500000)⟩⟩, ⟨.polynomial 98, [71, 40, 46, 13, 56], ⟨239, true, (16021/100000)⟩⟩, ⟨.polynomial 75, [15, 63, 90, 2, 57], ⟨358, true, (152673/1000000)⟩⟩, ⟨.polynomial 76, [3, 42, 15, 64, 58], ⟨389, true, (18923/125000)⟩⟩]
def state87 : List Endpoint := [⟨389, true, (18923/125000)⟩, ⟨358, true, (152673/1000000)⟩, ⟨239, true, (16021/100000)⟩, ⟨235, true, (80919/500000)⟩, ⟨138, true, (20061/200000)⟩, ⟨234, true, (55669/500000)⟩, ⟨38, true, (48657/500000)⟩, ⟨18, true, (95759/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 129, [21, 87, 118, 15, 73], ⟨456, true, (124771/1000000)⟩⟩, ⟨.polynomial 100, [119, 14, 19, 88, 74], ⟨469, true, (27319/200000)⟩⟩, ⟨.polynomial 77, [16, 114, 118, 12, 103], ⟨589, true, (65551/500000)⟩⟩, ⟨.polynomial 138, [77, 79, 28, 7, 76], ⟨128, true, (75463/500000)⟩⟩, ⟨.polynomial 117, [28, 114, 124, 68, 41], ⟨257, true, (82277/500000)⟩⟩, ⟨.polynomial 139, [7, 71, 125, 21, 107], ⟨379, true, (105421/1000000)⟩⟩, ⟨.polynomial 118, [29, 116, 126, 122, 43], ⟨259, true, (74221/500000)⟩⟩, ⟨.polynomial 130, [25, 117, 1, 123, 44], ⟨359, true, (139113/1000000)⟩⟩]
def state88 : List Endpoint := [⟨359, true, (139113/1000000)⟩, ⟨259, true, (74221/500000)⟩, ⟨379, true, (105421/1000000)⟩, ⟨257, true, (82277/500000)⟩, ⟨128, true, (75463/500000)⟩, ⟨589, true, (65551/500000)⟩, ⟨469, true, (27319/200000)⟩, ⟨456, true, (124771/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨359, true, (139113/1000000)⟩, ⟨259, true, (74221/500000)⟩, ⟨257, true, (82277/500000)⟩, ⟨128, true, (75463/500000)⟩, ⟨589, true, (65551/500000)⟩, ⟨469, true, (27319/200000)⟩, ⟨456, true, (124771/1000000)⟩, ⟨389, true, (18923/125000)⟩, ⟨358, true, (152673/1000000)⟩, ⟨239, true, (16021/100000)⟩, ⟨235, true, (80919/500000)⟩, ⟨138, true, (20061/200000)⟩, ⟨234, true, (55669/500000)⟩, ⟨38, true, (48657/500000)⟩, ⟨18, true, (95759/1000000)⟩, ⟨14, true, (148081/1000000)⟩, ⟨169, true, (4551/12500)⟩, ⟨156, true, (188217/500000)⟩, ⟨478, true, (13021/40000)⟩, ⟨149, true, (419459/1000000)⟩, ⟨458, true, (38619/125000)⟩, ⟨145, true, (208291/500000)⟩, ⟨139, true, (416799/1000000)⟩, ⟨135, true, (478003/1000000)⟩, ⟨346, false, (204541/1000000)⟩, ⟨347, true, (7199/20000)⟩, ⟨345, true, (34539/100000)⟩, ⟨129, true, (411211/1000000)⟩, ⟨249, true, (229463/500000)⟩, ⟨247, true, (49319/125000)⟩, ⟨124, true, (449673/1000000)⟩, ⟨245, true, (404943/1000000)⟩, ⟨58, true, (2727/5000)⟩, ⟨56, true, (407851/1000000)⟩, ⟨45, true, (29653/62500)⟩, ⟨35, true, (32037/62500)⟩, ⟨34, true, (210263/500000)⟩, ⟨29, true, (426129/1000000)⟩, ⟨25, true, (95921/200000)⟩, ⟨24, true, (108257/250000)⟩, ⟨237, true, (28371/250000)⟩, ⟨367, false, (140679/500000)⟩, ⟨78, true, (116013/500000)⟩, ⟨37, true, (4499/20000)⟩, ⟨27, true, (112803/500000)⟩, ⟨369, true, (92487/500000)⟩, ⟨367, true, (3479/20000)⟩, ⟨136, true, (22979/100000)⟩, ⟨267, true, (26069/125000)⟩, ⟨126, true, (127829/500000)⟩, ⟨236, true, (6607/62500)⟩, ⟨347, false, (471491/1000000)⟩, ⟨368, false, (54713/200000)⟩, ⟨679, false, (10663/40000)⟩, ⟨156, false, (20923/40000)⟩, ⟨136, false, (396117/1000000)⟩, ⟨356, false, (141003/500000)⟩, ⟨578, true, (110187/500000)⟩, ⟨567, true, (165217/1000000)⟩, ⟨457, true, (217281/1000000)⟩, ⟨368, true, (49679/500000)⟩, ⟨179, true, (68399/500000)⟩, ⟨678, true, (5581/40000)⟩, ⟨378, true, (69/625)⟩, ⟨357, true, (97321/500000)⟩, ⟨167, true, (26229/250000)⟩, ⟨345, false, (106077/200000)⟩, ⟨135, false, (659053/1000000)⟩, ⟨134, false, (147533/250000)⟩, ⟨148, true, (6549/15625)⟩, ⟨48, true, (85323/200000)⟩, ⟨146, true, (20203/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 60, 62, 63, 64, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 87, 95, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 80, [87, 36, 60, 34, 8, 103, 81], ⟨356, true, (66699/500000)⟩⟩, ⟨.polynomial 145, [89, 44, 23, 103, 1, 101, 68], ⟨79, true, (27547/250000)⟩⟩, ⟨.polynomial 140, [57, 81, 25, 99, 1, 32, 19], ⟨234, false, (224317/500000)⟩⟩, ⟨.polynomial 121, [21, 53, 66, 100, 96, 51, 54], ⟨268, true, (135897/1000000)⟩⟩, ⟨.polynomial 81, [27, 0, 21, 102, 3, 7, 59], ⟨258, true, (60639/200000)⟩⟩, ⟨.polynomial 122, [21, 103, 50, 8, 27, 1, 60], ⟨289, true, (74737/250000)⟩⟩, ⟨.polynomial 12, [21, 102, 97, 43, 106, 34, 84], ⟨47, true, (166929/1000000)⟩⟩, ⟨.polynomial 83, [17, 78, 6, 37, 57, 28, 75], ⟨256, true, (203973/1000000)⟩⟩]
def state89 : List Endpoint := [⟨256, true, (203973/1000000)⟩, ⟨47, true, (166929/1000000)⟩, ⟨289, true, (74737/250000)⟩, ⟨258, true, (60639/200000)⟩, ⟨268, true, (135897/1000000)⟩, ⟨234, false, (224317/500000)⟩, ⟨79, true, (27547/250000)⟩, ⟨356, true, (66699/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 104, [58, 27, 53, 38, 17, 79, 76], ⟨269, true, (24351/100000)⟩⟩, ⟨.polynomial 146, [49, 78, 72, 39, 107, 100, 77], ⟨278, true, (8969/50000)⟩⟩, ⟨.polynomial 131, [116, 99, 108, 113, 23, 107, 34], ⟨28, true, (8051/62500)⟩⟩, ⟨.polynomial 105, [116, 16, 38, 114, 110, 108, 94], ⟨146, true, (51769/500000)⟩⟩, ⟨.polynomial 85, [117, 98, 39, 114, 111, 14, 95], ⟨157, true, (13507/125000)⟩⟩, ⟨.polynomial 27, [52, 100, 110, 45, 116, 8, 89], ⟨26, true, (123803/500000)⟩⟩, ⟨.polynomial 132, [53, 1, 45, 114, 52, 105, 96], ⟨127, true, (37407/200000)⟩⟩, ⟨.polynomial 133, [51, 2, 41, 115, 50, 106, 97], ⟨137, true, (22687/125000)⟩⟩]
def state90 : List Endpoint := [⟨137, true, (22687/125000)⟩, ⟨127, true, (37407/200000)⟩, ⟨26, true, (123803/500000)⟩, ⟨157, true, (13507/125000)⟩, ⟨146, true, (51769/500000)⟩, ⟨28, true, (8051/62500)⟩, ⟨278, true, (8969/50000)⟩, ⟨269, true, (24351/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 106, [36, 116, 48, 107, 86, 3, 98], ⟨178, true, (4549/25000)⟩⟩, ⟨.polynomial 29, [53, 104, 51, 77, 52, 106, 83], ⟨68, true, (15781/62500)⟩⟩, ⟨.polynomial 123, [30, 80, 47, 78, 58, 107, 69], ⟨268, true, (34619/250000)⟩⟩, ⟨.polynomial 30, [40, 79, 42, 108, 114, 106, 85], ⟨168, true, (236273/1000000)⟩⟩, ⟨.polynomial 107, [108, 109, 39, 107, 112, 0, 97], ⟨689, true, (7561/62500)⟩⟩, ⟨.polynomial 124, [127, 107, 31, 19, 56, 117, 105], ⟨379, true, (107467/1000000)⟩⟩, ⟨.polynomial 108, [17, 20, 54, 118, 11, 108, 106], ⟨789, true, (13929/100000)⟩⟩, ⟨.polynomial 86, [49, 84, 44, 1, 118, 109, 90], ⟨479, true, (199511/1000000)⟩⟩]
def state91 : List Endpoint := [⟨479, true, (199511/1000000)⟩, ⟨789, true, (13929/100000)⟩, ⟨379, true, (107467/1000000)⟩, ⟨689, true, (7561/62500)⟩, ⟨168, true, (236273/1000000)⟩, ⟨268, true, (34619/250000)⟩, ⟨68, true, (15781/62500)⟩, ⟨178, true, (4549/25000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨479, true, (199511/1000000)⟩, ⟨789, true, (13929/100000)⟩, ⟨379, true, (107467/1000000)⟩, ⟨689, true, (7561/62500)⟩, ⟨168, true, (236273/1000000)⟩, ⟨268, true, (34619/250000)⟩, ⟨68, true, (15781/62500)⟩, ⟨178, true, (4549/25000)⟩, ⟨137, true, (22687/125000)⟩, ⟨127, true, (37407/200000)⟩, ⟨26, true, (123803/500000)⟩, ⟨157, true, (13507/125000)⟩, ⟨146, true, (51769/500000)⟩, ⟨28, true, (8051/62500)⟩, ⟨278, true, (8969/50000)⟩, ⟨269, true, (24351/100000)⟩, ⟨256, true, (203973/1000000)⟩, ⟨47, true, (166929/1000000)⟩, ⟨289, true, (74737/250000)⟩, ⟨258, true, (60639/200000)⟩, ⟨234, false, (224317/500000)⟩, ⟨79, true, (27547/250000)⟩, ⟨356, true, (66699/500000)⟩, ⟨359, true, (139113/1000000)⟩, ⟨259, true, (74221/500000)⟩, ⟨257, true, (82277/500000)⟩, ⟨128, true, (75463/500000)⟩, ⟨589, true, (65551/500000)⟩, ⟨469, true, (27319/200000)⟩, ⟨456, true, (124771/1000000)⟩, ⟨389, true, (18923/125000)⟩, ⟨358, true, (152673/1000000)⟩, ⟨235, true, (80919/500000)⟩, ⟨138, true, (20061/200000)⟩, ⟨234, true, (55669/500000)⟩, ⟨38, true, (48657/500000)⟩, ⟨18, true, (95759/1000000)⟩, ⟨14, true, (148081/1000000)⟩, ⟨347, true, (7199/20000)⟩, ⟨247, true, (49319/125000)⟩, ⟨56, true, (407851/1000000)⟩, ⟨35, true, (32037/62500)⟩, ⟨34, true, (210263/500000)⟩, ⟨367, false, (140679/500000)⟩, ⟨78, true, (116013/500000)⟩, ⟨37, true, (4499/20000)⟩, ⟨27, true, (112803/500000)⟩, ⟨369, true, (92487/500000)⟩, ⟨367, true, (3479/20000)⟩, ⟨136, true, (22979/100000)⟩, ⟨267, true, (26069/125000)⟩, ⟨126, true, (127829/500000)⟩, ⟨347, false, (471491/1000000)⟩, ⟨368, false, (54713/200000)⟩, ⟨679, false, (10663/40000)⟩, ⟨156, false, (20923/40000)⟩, ⟨356, false, (141003/500000)⟩, ⟨578, true, (110187/500000)⟩, ⟨567, true, (165217/1000000)⟩, ⟨457, true, (217281/1000000)⟩, ⟨179, true, (68399/500000)⟩, ⟨357, true, (97321/500000)⟩, ⟨167, true, (26229/250000)⟩, ⟨135, false, (659053/1000000)⟩, ⟨134, false, (147533/250000)⟩, ⟨148, true, (6549/15625)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 49, 53, 57, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 85, 88, 89, 91, 92, 93, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 31, [10, 95, 89], ⟨24, true, (216803/500000)⟩⟩, ⟨.polynomial 32, [47, 95, 26], ⟨25, true, (12079/25000)⟩⟩, ⟨.polynomial 33, [78, 23, 90], ⟨27, false, (186197/500000)⟩⟩, ⟨.polynomial 33, [49, 24, 91], ⟨29, true, (214397/500000)⟩⟩, ⟨.polynomial 35, [49, 25, 6], ⟨39, true, (88521/200000)⟩⟩, ⟨.polynomial 87, [22, 99, 64], ⟨45, true, (47721/100000)⟩⟩, ⟨.polynomial 36, [101, 12, 88], ⟨48, true, (13703/31250)⟩⟩, ⟨.polynomial 37, [51, 28, 8], ⟨89, true, (15047/31250)⟩⟩]
def state92 : List Endpoint := [⟨89, true, (15047/31250)⟩, ⟨48, true, (13703/31250)⟩, ⟨45, true, (47721/100000)⟩, ⟨39, true, (88521/200000)⟩, ⟨29, true, (214397/500000)⟩, ⟨27, false, (186197/500000)⟩, ⟨25, true, (12079/25000)⟩, ⟨24, true, (216803/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 38, [97, 24, 37], ⟨245, true, (26359/62500)⟩⟩, ⟨.polynomial 125, [98, 60, 21], ⟨124, true, (113049/250000)⟩⟩, ⟨.polynomial 40, [99, 25, 38], ⟨249, true, (94621/200000)⟩⟩, ⟨.polynomial 88, [36, 20, 22], ⟨125, true, (91929/200000)⟩⟩, ⟨.polynomial 42, [99, 34, 41], ⟨345, true, (351169/1000000)⟩⟩, ⟨.polynomial 147, [100, 62, 25], ⟨134, true, (53291/125000)⟩⟩, ⟨.polynomial 134, [78, 81, 79], ⟨138, false, (104999/250000)⟩⟩, ⟨.polynomial 44, [102, 62, 43], ⟨349, true, (414569/1000000)⟩⟩]
def state93 : List Endpoint := [⟨349, true, (414569/1000000)⟩, ⟨138, false, (104999/250000)⟩, ⟨134, true, (53291/125000)⟩, ⟨345, true, (351169/1000000)⟩, ⟨125, true, (91929/200000)⟩, ⟨249, true, (94621/200000)⟩, ⟨124, true, (113049/250000)⟩, ⟨245, true, (26359/62500)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 126, [77, 24, 27], ⟨135, true, (242097/500000)⟩⟩, ⟨.polynomial 148, [73, 70, 97], ⟨358, false, (462571/1000000)⟩⟩, ⟨.polynomial 45, [77, 102, 29], ⟨145, true, (418337/1000000)⟩⟩, ⟨.polynomial 46, [31, 101, 23], ⟨148, true, (432811/1000000)⟩⟩, ⟨.polynomial 89, [104, 20, 80], ⟨149, true, (429309/1000000)⟩⟩, ⟨.polynomial 141, [32, 79, 83], ⟨156, true, (378189/1000000)⟩⟩, ⟨.polynomial 135, [33, 79, 29], ⟨158, true, (51039/100000)⟩⟩, ⟨.polynomial 47, [30, 83, 24], ⟨189, true, (7157/15625)⟩⟩]
def state94 : List Endpoint := [⟨189, true, (7157/15625)⟩, ⟨158, true, (51039/100000)⟩, ⟨156, true, (378189/1000000)⟩, ⟨149, true, (429309/1000000)⟩, ⟨148, true, (432811/1000000)⟩, ⟨145, true, (418337/1000000)⟩, ⟨358, false, (462571/1000000)⟩, ⟨135, true, (242097/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 137, [67, 78], ⟨369, false, (380513/1000000)⟩⟩, ⟨.polynomial 149, [8, 80], ⟨136, true, (118309/500000)⟩⟩, ⟨.polynomial 150, [4, 89], ⟨356, true, (67273/500000)⟩⟩, ⟨.polynomial 142, [70, 80], ⟨378, false, (192031/500000)⟩⟩, ⟨.polynomial 127, [62], ⟨123, true, (55669/500000)⟩⟩, ⟨.polynomial 53, [10], ⟨134, false, (581663/1000000)⟩⟩, ⟨.polynomial 53, [16], ⟨145, false, (71709/125000)⟩⟩, ⟨.polynomial 54, [18], ⟨135, false, (648831/1000000)⟩⟩]
def state95 : List Endpoint := [⟨135, false, (648831/1000000)⟩, ⟨145, false, (71709/125000)⟩, ⟨134, false, (581663/1000000)⟩, ⟨123, true, (55669/500000)⟩, ⟨378, false, (192031/500000)⟩, ⟨356, true, (67273/500000)⟩, ⟨136, true, (118309/500000)⟩, ⟨369, false, (380513/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 54, [15], ⟨345, false, (257903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [111, 122, 128, 43, 125, 42, 117], ⟨167, true, (52837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [110, 122, 55, 80, 75, 66, 57], ⟨357, true, (6369/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [111, 123, 56, 81, 70, 125, 65], ⟨378, true, (116581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [112, 124, 57, 82, 30, 27, 121], ⟨457, true, (54503/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [113, 125, 58, 83, 43, 42, 40], ⟨678, true, (18197/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [113, 1, 132, 55, 129, 17, 119], ⟨179, true, (17291/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [111, 68, 55, 128, 129, 125, 70], ⟨368, true, (50521/500000)⟩⟩]
def state96 : List Endpoint := [⟨368, true, (50521/500000)⟩, ⟨179, true, (17291/125000)⟩, ⟨678, true, (18197/125000)⟩, ⟨457, true, (54503/250000)⟩, ⟨378, true, (116581/1000000)⟩, ⟨357, true, (6369/31250)⟩, ⟨167, true, (52837/500000)⟩, ⟨345, false, (257903/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨368, true, (50521/500000)⟩, ⟨179, true, (17291/125000)⟩, ⟨678, true, (18197/125000)⟩, ⟨378, true, (116581/1000000)⟩, ⟨357, true, (6369/31250)⟩, ⟨167, true, (52837/500000)⟩, ⟨345, false, (257903/500000)⟩, ⟨135, false, (648831/1000000)⟩, ⟨145, false, (71709/125000)⟩, ⟨134, false, (581663/1000000)⟩, ⟨123, true, (55669/500000)⟩, ⟨378, false, (192031/500000)⟩, ⟨356, true, (67273/500000)⟩, ⟨136, true, (118309/500000)⟩, ⟨369, false, (380513/1000000)⟩, ⟨189, true, (7157/15625)⟩, ⟨158, true, (51039/100000)⟩, ⟨156, true, (378189/1000000)⟩, ⟨149, true, (429309/1000000)⟩, ⟨148, true, (432811/1000000)⟩, ⟨145, true, (418337/1000000)⟩, ⟨358, false, (462571/1000000)⟩, ⟨135, true, (242097/500000)⟩, ⟨349, true, (414569/1000000)⟩, ⟨138, false, (104999/250000)⟩, ⟨134, true, (53291/125000)⟩, ⟨345, true, (351169/1000000)⟩, ⟨125, true, (91929/200000)⟩, ⟨249, true, (94621/200000)⟩, ⟨124, true, (113049/250000)⟩, ⟨245, true, (26359/62500)⟩, ⟨89, true, (15047/31250)⟩, ⟨48, true, (13703/31250)⟩, ⟨39, true, (88521/200000)⟩, ⟨29, true, (214397/500000)⟩, ⟨27, false, (186197/500000)⟩, ⟨25, true, (12079/25000)⟩, ⟨24, true, (216803/500000)⟩, ⟨479, true, (199511/1000000)⟩, ⟨379, true, (107467/1000000)⟩, ⟨137, true, (22687/125000)⟩, ⟨127, true, (37407/200000)⟩, ⟨157, true, (13507/125000)⟩, ⟨146, true, (51769/500000)⟩, ⟨28, true, (8051/62500)⟩, ⟨278, true, (8969/50000)⟩, ⟨256, true, (203973/1000000)⟩, ⟨47, true, (166929/1000000)⟩, ⟨289, true, (74737/250000)⟩, ⟨258, true, (60639/200000)⟩, ⟨234, false, (224317/500000)⟩, ⟨79, true, (27547/250000)⟩, ⟨359, true, (139113/1000000)⟩, ⟨259, true, (74221/500000)⟩, ⟨257, true, (82277/500000)⟩, ⟨128, true, (75463/500000)⟩, ⟨589, true, (65551/500000)⟩, ⟨456, true, (124771/1000000)⟩, ⟨389, true, (18923/125000)⟩, ⟨235, true, (80919/500000)⟩, ⟨138, true, (20061/200000)⟩, ⟨234, true, (55669/500000)⟩, ⟨38, true, (48657/500000)⟩, ⟨18, true, (95759/1000000)⟩, ⟨14, true, (148081/1000000)⟩, ⟨347, true, (7199/20000)⟩, ⟨247, true, (49319/125000)⟩, ⟨56, true, (407851/1000000)⟩, ⟨35, true, (32037/62500)⟩, ⟨34, true, (210263/500000)⟩, ⟨367, true, (3479/20000)⟩, ⟨267, true, (26069/125000)⟩, ⟨347, false, (471491/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 88, 90, 92, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [73, 90, 71, 96, 53, 92, 86], ⟨569, true, (25409/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [79, 2, 96, 42, 31, 21, 93], ⟨457, true, (56143/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [80, 3, 97, 43, 48, 19, 1], ⟨567, true, (85457/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [81, 4, 98, 44, 52, 19, 59], ⟨578, true, (14609/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [82, 5, 99, 45, 52, 19], ⟨789, true, (72927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [11, 62, 17, 99, 12, 13], ⟨156, false, (256121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [15, 49, 19, 100, 12, 28], ⟨356, false, (52821/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [16, 50, 20, 101, 16], ⟨136, false, (3081/8000)⟩⟩]
def state97 : List Endpoint := [⟨136, false, (3081/8000)⟩, ⟨356, false, (52821/200000)⟩, ⟨156, false, (256121/500000)⟩, ⟨789, true, (72927/500000)⟩, ⟨578, true, (14609/62500)⟩, ⟨567, true, (85457/500000)⟩, ⟨457, true, (56143/250000)⟩, ⟨569, true, (25409/250000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [17, 51, 21, 102, 34, 28], ⟨456, true, (25879/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [18, 52, 22, 103, 32, 27], ⟨469, true, (28487/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [82, 100, 80, 104, 113, 74, 109], ⟨16, true, (113321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,8, true⟩, [83, 101, 81, 105, 85, 22], ⟨368, false, (129239/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [19, 54, 52, 16, 33, 36], ⟨378, false, (186081/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 55, 104, 11, 115, 80, 2], ⟨67, true, (37999/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [22, 56, 105, 12, 20, 23], ⟨347, false, (230713/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [23, 57, 106, 13, 23], ⟨457, false, (46577/125000)⟩⟩]
def state98 : List Endpoint := [⟨457, false, (46577/125000)⟩, ⟨347, false, (230713/500000)⟩, ⟨67, true, (37999/250000)⟩, ⟨378, false, (186081/500000)⟩, ⟨368, false, (129239/500000)⟩, ⟨16, true, (113321/1000000)⟩, ⟨469, true, (28487/200000)⟩, ⟨456, true, (25879/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [93, 103, 105, 7, 53, 52, 60], ⟨26, true, (256159/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [94, 104, 106, 8, 86, 85, 79], ⟨36, true, (59997/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [95, 105, 107, 9, 79, 77, 115], ⟨236, true, (54921/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [96, 106, 108, 10, 48, 46, 74], ⟨126, true, (134387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [97, 107, 109, 11, 86, 74, 65], ⟨267, true, (106487/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [98, 108, 110, 12, 49, 74, 69], ⟨269, true, (125811/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [99, 109, 111, 13, 47, 44, 82], ⟨136, true, (118729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [100, 110, 112, 14, 88, 27, 26], ⟨367, true, (180451/1000000)⟩⟩]
def state99 : List Endpoint := [⟨367, true, (180451/1000000)⟩, ⟨136, true, (118729/500000)⟩, ⟨269, true, (125811/500000)⟩, ⟨267, true, (106487/500000)⟩, ⟨126, true, (134387/500000)⟩, ⟨236, true, (54921/500000)⟩, ⟨36, true, (59997/250000)⟩, ⟨26, true, (256159/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨367, true, (180451/1000000)⟩, ⟨136, true, (118729/500000)⟩, ⟨269, true, (125811/500000)⟩, ⟨267, true, (106487/500000)⟩, ⟨126, true, (134387/500000)⟩, ⟨236, true, (54921/500000)⟩, ⟨36, true, (59997/250000)⟩, ⟨26, true, (256159/1000000)⟩, ⟨457, false, (46577/125000)⟩, ⟨347, false, (230713/500000)⟩, ⟨67, true, (37999/250000)⟩, ⟨378, false, (186081/500000)⟩, ⟨368, false, (129239/500000)⟩, ⟨469, true, (28487/200000)⟩, ⟨456, true, (25879/200000)⟩, ⟨136, false, (3081/8000)⟩, ⟨356, false, (52821/200000)⟩, ⟨156, false, (256121/500000)⟩, ⟨789, true, (72927/500000)⟩, ⟨578, true, (14609/62500)⟩, ⟨567, true, (85457/500000)⟩, ⟨457, true, (56143/250000)⟩, ⟨368, true, (50521/500000)⟩, ⟨179, true, (17291/125000)⟩, ⟨678, true, (18197/125000)⟩, ⟨378, true, (116581/1000000)⟩, ⟨357, true, (6369/31250)⟩, ⟨167, true, (52837/500000)⟩, ⟨345, false, (257903/500000)⟩, ⟨135, false, (648831/1000000)⟩, ⟨145, false, (71709/125000)⟩, ⟨134, false, (581663/1000000)⟩, ⟨123, true, (55669/500000)⟩, ⟨356, true, (67273/500000)⟩, ⟨369, false, (380513/1000000)⟩, ⟨148, true, (432811/1000000)⟩, ⟨349, true, (414569/1000000)⟩, ⟨89, true, (15047/31250)⟩, ⟨48, true, (13703/31250)⟩, ⟨39, true, (88521/200000)⟩, ⟨29, true, (214397/500000)⟩, ⟨27, false, (186197/500000)⟩, ⟨24, true, (216803/500000)⟩, ⟨479, true, (199511/1000000)⟩, ⟨379, true, (107467/1000000)⟩, ⟨137, true, (22687/125000)⟩, ⟨127, true, (37407/200000)⟩, ⟨157, true, (13507/125000)⟩, ⟨146, true, (51769/500000)⟩, ⟨28, true, (8051/62500)⟩, ⟨256, true, (203973/1000000)⟩, ⟨47, true, (166929/1000000)⟩, ⟨234, false, (224317/500000)⟩, ⟨79, true, (27547/250000)⟩, ⟨359, true, (139113/1000000)⟩, ⟨257, true, (82277/500000)⟩, ⟨389, true, (18923/125000)⟩, ⟨235, true, (80919/500000)⟩, ⟨18, true, (95759/1000000)⟩, ⟨34, true, (210263/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 43, 47, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 74, 75, 76, 78, 82, 83, 87, 93, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [64, 74, 76, 14, 36, 54, 56], ⟨369, true, (48907/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [65, 75, 77, 15, 44, 74, 19], ⟨679, true, (25557/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [65, 25, 45, 80, 44, 93, 42], ⟨27, true, (229113/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [66, 26, 46, 81, 62, 93, 42], ⟨37, true, (228201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 27, 47, 82, 42, 62, 41], ⟨78, true, (48091/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [68, 28, 48, 83, 86, 20, 39], ⟨367, false, (134737/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [69, 29, 49, 84, 69], ⟨479, false, (172127/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [24, 34, 27, 54, 64, 39, 12], ⟨237, true, (121067/1000000)⟩⟩]
def state100 : List Endpoint := [⟨237, true, (121067/1000000)⟩, ⟨479, false, (172127/500000)⟩, ⟨367, false, (134737/500000)⟩, ⟨78, true, (48091/200000)⟩, ⟨37, true, (228201/1000000)⟩, ⟨27, true, (229113/1000000)⟩, ⟨679, true, (25557/200000)⟩, ⟨369, true, (48907/250000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 0, [15, 97, 91], ⟨24, true, (442159/1000000)⟩⟩, ⟨.polynomial 56, [6, 97, 64], ⟨25, true, (486667/1000000)⟩⟩, ⟨.polynomial 1, [16, 99, 91], ⟨34, true, (106497/250000)⟩⟩, ⟨.polynomial 58, [7, 99, 37], ⟨35, true, (525009/1000000)⟩⟩, ⟨.polynomial 60, [63, 100, 33], ⟨45, true, (484501/1000000)⟩⟩, ⟨.polynomial 61, [101, 23, 33], ⟨56, true, (41591/100000)⟩⟩, ⟨.polynomial 62, [102, 9, 33], ⟨58, true, (567199/1000000)⟩⟩, ⟨.polynomial 63, [10, 68, 33], ⟨89, true, (496497/1000000)⟩⟩]
def state101 : List Endpoint := [⟨89, true, (496497/1000000)⟩, ⟨58, true, (567199/1000000)⟩, ⟨56, true, (41591/100000)⟩, ⟨45, true, (484501/1000000)⟩, ⟨35, true, (525009/1000000)⟩, ⟨34, true, (106497/250000)⟩, ⟨25, true, (486667/1000000)⟩, ⟨24, true, (442159/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 93, [99, 66, 30], ⟨245, true, (6662/15625)⟩⟩, ⟨.polynomial 113, [100, 21, 65], ⟨124, true, (14541/31250)⟩⟩, ⟨.polynomial 64, [101, 21, 95], ⟨247, true, (199487/500000)⟩⟩, ⟨.polynomial 65, [102, 21, 32], ⟨249, true, (487057/1000000)⟩⟩, ⟨.polynomial 2, [66, 102, 43], ⟨129, true, (418363/1000000)⟩⟩, ⟨.polynomial 95, [102, 54, 35], ⟨345, true, (356941/1000000)⟩⟩, ⟨.polynomial 151, [103, 23, 70], ⟨134, true, (108499/250000)⟩⟩, ⟨.polynomial 66, [104, 23, 100], ⟨347, true, (366451/1000000)⟩⟩]
def state102 : List Endpoint := [⟨347, true, (366451/1000000)⟩, ⟨134, true, (108499/250000)⟩, ⟨345, true, (356941/1000000)⟩, ⟨129, true, (418363/1000000)⟩, ⟨249, true, (487057/1000000)⟩, ⟨247, true, (199487/500000)⟩, ⟨124, true, (14541/31250)⟩, ⟨245, true, (6662/15625)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 66, [33, 24, 101], ⟨346, false, (7519/40000)⟩⟩, ⟨.polynomial 67, [106, 24, 38], ⟨349, true, (431063/1000000)⟩⟩, ⟨.polynomial 114, [52, 71, 73], ⟨135, true, (6167/12500)⟩⟩, ⟨.polynomial 68, [72, 71, 50], ⟨139, true, (427291/1000000)⟩⟩, ⟨.polynomial 69, [49, 106, 75], ⟨145, true, (106407/250000)⟩⟩, ⟨.polynomial 96, [43, 105, 103], ⟨458, true, (63079/200000)⟩⟩, ⟨.polynomial 97, [108, 73, 53], ⟨149, true, (430839/1000000)⟩⟩, ⟨.polynomial 70, [108, 107, 55], ⟨478, true, (41447/125000)⟩⟩]
def state103 : List Endpoint := [⟨478, true, (41447/125000)⟩, ⟨149, true, (430839/1000000)⟩, ⟨458, true, (63079/200000)⟩, ⟨145, true, (106407/250000)⟩, ⟨139, true, (427291/1000000)⟩, ⟨135, true, (6167/12500)⟩, ⟨349, true, (431063/1000000)⟩, ⟨346, false, (7519/40000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 71, [79, 52, 59], ⟨156, true, (96161/250000)⟩⟩, ⟨.polynomial 115, [60, 56, 31], ⟨169, true, (371787/1000000)⟩⟩, ⟨.polynomial 128, [25, 120, 125, 85, 75], ⟨14, true, (15211/100000)⟩⟩, ⟨.polynomial 152, [25, 120, 126, 122, 105], ⟨15, true, (4683/50000)⟩⟩, ⟨.polynomial 143, [127, 20, 85, 121, 106], ⟨18, true, (20207/200000)⟩⟩, ⟨.polynomial 144, [129, 117, 26, 121, 89], ⟨38, true, (1681/15625)⟩⟩, ⟨.polynomial 116, [70, 118, 122, 15, 90], ⟨138, true, (22609/200000)⟩⟩, ⟨.polynomial 153, [31, 119, 123, 15, 50], ⟨234, true, (60913/500000)⟩⟩]
def state104 : List Endpoint := [⟨234, true, (60913/500000)⟩, ⟨138, true, (22609/200000)⟩, ⟨38, true, (1681/15625)⟩, ⟨18, true, (20207/200000)⟩, ⟨15, true, (4683/50000)⟩, ⟨14, true, (15211/100000)⟩, ⟨169, true, (371787/1000000)⟩, ⟨156, true, (96161/250000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨234, true, (60913/500000)⟩, ⟨138, true, (22609/200000)⟩, ⟨38, true, (1681/15625)⟩, ⟨18, true, (20207/200000)⟩, ⟨15, true, (4683/50000)⟩, ⟨14, true, (15211/100000)⟩, ⟨169, true, (371787/1000000)⟩, ⟨156, true, (96161/250000)⟩, ⟨478, true, (41447/125000)⟩, ⟨149, true, (430839/1000000)⟩, ⟨458, true, (63079/200000)⟩, ⟨145, true, (106407/250000)⟩, ⟨139, true, (427291/1000000)⟩, ⟨135, true, (6167/12500)⟩, ⟨349, true, (431063/1000000)⟩, ⟨346, false, (7519/40000)⟩, ⟨347, true, (366451/1000000)⟩, ⟨134, true, (108499/250000)⟩, ⟨345, true, (356941/1000000)⟩, ⟨129, true, (418363/1000000)⟩, ⟨249, true, (487057/1000000)⟩, ⟨247, true, (199487/500000)⟩, ⟨124, true, (14541/31250)⟩, ⟨245, true, (6662/15625)⟩, ⟨58, true, (567199/1000000)⟩, ⟨56, true, (41591/100000)⟩, ⟨45, true, (484501/1000000)⟩, ⟨35, true, (525009/1000000)⟩, ⟨34, true, (106497/250000)⟩, ⟨25, true, (486667/1000000)⟩, ⟨24, true, (442159/1000000)⟩, ⟨237, true, (121067/1000000)⟩, ⟨479, false, (172127/500000)⟩, ⟨367, false, (134737/500000)⟩, ⟨78, true, (48091/200000)⟩, ⟨37, true, (228201/1000000)⟩, ⟨27, true, (229113/1000000)⟩, ⟨369, true, (48907/250000)⟩, ⟨367, true, (180451/1000000)⟩, ⟨136, true, (118729/500000)⟩, ⟨267, true, (106487/500000)⟩, ⟨126, true, (134387/500000)⟩, ⟨236, true, (54921/500000)⟩, ⟨457, false, (46577/125000)⟩, ⟨347, false, (230713/500000)⟩, ⟨368, false, (129239/500000)⟩, ⟨136, false, (3081/8000)⟩, ⟨356, false, (52821/200000)⟩, ⟨156, false, (256121/500000)⟩, ⟨578, true, (14609/62500)⟩, ⟨567, true, (85457/500000)⟩, ⟨457, true, (56143/250000)⟩, ⟨368, true, (50521/500000)⟩, ⟨179, true, (17291/125000)⟩, ⟨678, true, (18197/125000)⟩, ⟨378, true, (116581/1000000)⟩, ⟨357, true, (6369/31250)⟩, ⟨167, true, (52837/500000)⟩, ⟨345, false, (257903/500000)⟩, ⟨135, false, (648831/1000000)⟩, ⟨145, false, (71709/125000)⟩, ⟨134, false, (581663/1000000)⟩, ⟨123, true, (55669/500000)⟩, ⟨356, true, (67273/500000)⟩, ⟨148, true, (432811/1000000)⟩, ⟨48, true, (13703/31250)⟩, ⟨146, true, (51769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 45, 48, 49, 52, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 78, 88, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 131, 132] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 74, [62, 63, 42, 13, 46], ⟨235, true, (22451/125000)⟩⟩, ⟨.polynomial 98, [63, 38, 43, 13, 47], ⟨239, true, (178423/1000000)⟩⟩, ⟨.polynomial 75, [15, 54, 65, 3, 48], ⟨358, true, (168931/1000000)⟩⟩, ⟨.polynomial 76, [4, 40, 15, 55, 49], ⟨389, true, (169527/1000000)⟩⟩, ⟨.polynomial 129, [22, 70, 92, 15, 65], ⟨456, true, (32897/250000)⟩⟩, ⟨.polynomial 100, [93, 14, 19, 71, 66], ⟨469, true, (29123/200000)⟩⟩, ⟨.polynomial 154, [16, 86, 92, 55, 49], ⟨589, true, (137057/1000000)⟩⟩, ⟨.polynomial 138, [69, 71, 29, 8, 68], ⟨128, true, (86639/500000)⟩⟩]
def state105 : List Endpoint := [⟨128, true, (86639/500000)⟩, ⟨589, true, (137057/1000000)⟩, ⟨469, true, (29123/200000)⟩, ⟨456, true, (32897/250000)⟩, ⟨389, true, (169527/1000000)⟩, ⟨358, true, (168931/1000000)⟩, ⟨239, true, (178423/1000000)⟩, ⟨235, true, (22451/125000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 139, [6, 61, 97, 20, 80], ⟨379, true, (111919/1000000)⟩⟩, ⟨.polynomial 118, [29, 89, 98, 95, 41], ⟨259, true, (78351/500000)⟩⟩, ⟨.polynomial 130, [24, 90, 1, 96, 42], ⟨359, true, (73343/500000)⟩⟩, ⟨.polynomial 80, [92, 39, 63, 37, 8, 106, 86], ⟨356, true, (138491/1000000)⟩⟩, ⟨.polynomial 145, [94, 47, 24, 106, 1, 105, 71], ⟨79, true, (114979/1000000)⟩⟩, ⟨.polynomial 140, [59, 86, 26, 103, 1, 35, 20], ⟨234, false, (202021/500000)⟩⟩, ⟨.polynomial 121, [22, 56, 69, 104, 101, 54, 58], ⟨268, true, (18169/125000)⟩⟩, ⟨.polynomial 81, [28, 0, 22, 106, 3, 7, 61], ⟨258, true, (85349/250000)⟩⟩]
def state106 : List Endpoint := [⟨258, true, (85349/250000)⟩, ⟨268, true, (18169/125000)⟩, ⟨234, false, (202021/500000)⟩, ⟨79, true, (114979/1000000)⟩, ⟨356, true, (138491/1000000)⟩, ⟨359, true, (73343/500000)⟩, ⟨259, true, (78351/500000)⟩, ⟨379, true, (111919/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 122, [22, 107, 53, 8, 28, 1, 62], ⟨289, true, (339063/1000000)⟩⟩, ⟨.polynomial 155, [22, 73, 102, 44, 110, 35, 76], ⟨47, true, (87097/500000)⟩⟩, ⟨.polynomial 83, [17, 84, 6, 40, 60, 29, 79], ⟨256, true, (44627/200000)⟩⟩, ⟨.polynomial 104, [61, 28, 56, 41, 17, 85, 80], ⟨269, true, (16851/62500)⟩⟩, ⟨.polynomial 22, [100, 42, 109, 31, 10, 105, 90], ⟨257, true, (169273/1000000)⟩⟩, ⟨.polynomial 131, [118, 104, 112, 116, 23, 111, 36], ⟨28, true, (145249/1000000)⟩⟩, ⟨.polynomial 105, [118, 16, 41, 117, 114, 112, 99], ⟨146, true, (106151/1000000)⟩⟩, ⟨.polynomial 85, [119, 103, 42, 117, 115, 2, 100], ⟨157, true, (54987/500000)⟩⟩]
def state107 : List Endpoint := [⟨157, true, (54987/500000)⟩, ⟨146, true, (106151/1000000)⟩, ⟨28, true, (145249/1000000)⟩, ⟨257, true, (169273/1000000)⟩, ⟨269, true, (16851/62500)⟩, ⟨256, true, (44627/200000)⟩, ⟨47, true, (87097/500000)⟩, ⟨289, true, (339063/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 27, [54, 105, 114, 48, 119, 8, 95], ⟨26, true, (130481/500000)⟩⟩, ⟨.polynomial 132, [55, 1, 48, 118, 54, 110, 101], ⟨127, true, (193533/1000000)⟩⟩, ⟨.polynomial 133, [54, 2, 44, 119, 53, 111, 102], ⟨137, true, (93383/500000)⟩⟩, ⟨.polynomial 106, [37, 120, 51, 112, 92, 3, 103], ⟨178, true, (94423/500000)⟩⟩, ⟨.polynomial 156, [28, 82, 115, 68, 119, 112, 61], ⟨248, true, (171409/1000000)⟩⟩, ⟨.polynomial 29, [57, 110, 55, 81, 56, 112, 87], ⟨68, true, (133187/500000)⟩⟩, ⟨.polynomial 123, [30, 84, 51, 82, 61, 113, 74], ⟨268, true, (75101/500000)⟩⟩, ⟨.polynomial 30, [42, 83, 44, 114, 48, 112, 89], ⟨168, true, (250579/1000000)⟩⟩]
def state108 : List Endpoint := [⟨168, true, (250579/1000000)⟩, ⟨268, true, (75101/500000)⟩, ⟨68, true, (133187/500000)⟩, ⟨248, true, (171409/1000000)⟩, ⟨178, true, (94423/500000)⟩, ⟨137, true, (93383/500000)⟩, ⟨127, true, (193533/1000000)⟩, ⟨26, true, (130481/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨168, true, (250579/1000000)⟩, ⟨268, true, (75101/500000)⟩, ⟨68, true, (133187/500000)⟩, ⟨248, true, (171409/1000000)⟩, ⟨178, true, (94423/500000)⟩, ⟨137, true, (93383/500000)⟩, ⟨127, true, (193533/1000000)⟩, ⟨26, true, (130481/500000)⟩, ⟨157, true, (54987/500000)⟩, ⟨146, true, (106151/1000000)⟩, ⟨28, true, (145249/1000000)⟩, ⟨257, true, (169273/1000000)⟩, ⟨269, true, (16851/62500)⟩, ⟨256, true, (44627/200000)⟩, ⟨47, true, (87097/500000)⟩, ⟨289, true, (339063/1000000)⟩, ⟨258, true, (85349/250000)⟩, ⟨234, false, (202021/500000)⟩, ⟨79, true, (114979/1000000)⟩, ⟨356, true, (138491/1000000)⟩, ⟨359, true, (73343/500000)⟩, ⟨259, true, (78351/500000)⟩, ⟨128, true, (86639/500000)⟩, ⟨589, true, (137057/1000000)⟩, ⟨469, true, (29123/200000)⟩, ⟨456, true, (32897/250000)⟩, ⟨389, true, (169527/1000000)⟩, ⟨358, true, (168931/1000000)⟩, ⟨239, true, (178423/1000000)⟩, ⟨235, true, (22451/125000)⟩, ⟨234, true, (60913/500000)⟩, ⟨138, true, (22609/200000)⟩, ⟨38, true, (1681/15625)⟩, ⟨18, true, (20207/200000)⟩, ⟨15, true, (4683/50000)⟩, ⟨14, true, (15211/100000)⟩, ⟨149, true, (430839/1000000)⟩, ⟨145, true, (106407/250000)⟩, ⟨347, true, (366451/1000000)⟩, ⟨134, true, (108499/250000)⟩, ⟨345, true, (356941/1000000)⟩, ⟨247, true, (199487/500000)⟩, ⟨58, true, (567199/1000000)⟩, ⟨56, true, (41591/100000)⟩, ⟨35, true, (525009/1000000)⟩, ⟨34, true, (106497/250000)⟩, ⟨78, true, (48091/200000)⟩, ⟨27, true, (229113/1000000)⟩, ⟨369, true, (48907/250000)⟩, ⟨367, true, (180451/1000000)⟩, ⟨136, true, (118729/500000)⟩, ⟨267, true, (106487/500000)⟩, ⟨126, true, (134387/500000)⟩, ⟨347, false, (230713/500000)⟩, ⟨368, false, (129239/500000)⟩, ⟨356, false, (52821/200000)⟩, ⟨156, false, (256121/500000)⟩, ⟨578, true, (14609/62500)⟩, ⟨567, true, (85457/500000)⟩, ⟨457, true, (56143/250000)⟩, ⟨179, true, (17291/125000)⟩, ⟨357, true, (6369/31250)⟩, ⟨167, true, (52837/500000)⟩, ⟨135, false, (648831/1000000)⟩, ⟨145, false, (71709/125000)⟩, ⟨134, false, (581663/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 43, 48, 49, 50, 53, 56, 57, 59, 60, 66, 68, 69, 70, 71, 72, 73, 76, 77, 79, 80, 81, 82, 83, 85, 88, 89, 91, 92, 93, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 107, [80, 81, 36, 79, 84, 0, 64], ⟨689, true, (125543/1000000)⟩⟩, ⟨.polynomial 124, [96, 79, 30, 19, 45, 88, 77], ⟨379, true, (56613/500000)⟩⟩, ⟨.polynomial 108, [18, 20, 44, 89, 12, 80, 78], ⟨789, true, (76457/500000)⟩⟩, ⟨.polynomial 86, [43, 63, 40, 1, 42, 81, 66], ⟨479, true, (10629/50000)⟩⟩, ⟨.polynomial 31, [11, 97, 92], ⟨24, true, (223481/500000)⟩⟩, ⟨.polynomial 32, [52, 97, 16], ⟨25, true, (245693/500000)⟩⟩, ⟨.polynomial 33, [53, 24, 93], ⟨29, true, (109273/250000)⟩⟩, ⟨.polynomial 87, [21, 99, 66], ⟨45, true, (245883/500000)⟩⟩]
def state109 : List Endpoint := [⟨45, true, (245883/500000)⟩, ⟨29, true, (109273/250000)⟩, ⟨25, true, (245693/500000)⟩, ⟨24, true, (223481/500000)⟩, ⟨479, true, (10629/50000)⟩, ⟨789, true, (76457/500000)⟩, ⟨379, true, (56613/500000)⟩, ⟨689, true, (125543/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 36, [101, 10, 89], ⟨48, true, (226187/500000)⟩⟩, ⟨.polynomial 37, [55, 27, 6], ⟨89, true, (127087/250000)⟩⟩, ⟨.polynomial 38, [98, 23, 35], ⟨245, true, (447723/1000000)⟩⟩, ⟨.polynomial 125, [99, 63, 20], ⟨124, true, (18717/40000)⟩⟩, ⟨.polynomial 40, [100, 24, 36], ⟨249, true, (508231/1000000)⟩⟩, ⟨.polynomial 88, [24, 19, 21], ⟨125, true, (23639/50000)⟩⟩, ⟨.polynomial 42, [100, 33, 39], ⟨345, true, (363079/1000000)⟩⟩, ⟨.polynomial 147, [101, 65, 24], ⟨134, true, (436609/1000000)⟩⟩]
def state110 : List Endpoint := [⟨134, true, (436609/1000000)⟩, ⟨345, true, (363079/1000000)⟩, ⟨125, true, (23639/50000)⟩, ⟨249, true, (508231/1000000)⟩, ⟨124, true, (18717/40000)⟩, ⟨245, true, (447723/1000000)⟩, ⟨89, true, (127087/250000)⟩, ⟨48, true, (226187/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 147, [81, 102, 25], ⟨136, false, (23907/62500)⟩⟩, ⟨.polynomial 134, [82, 84, 48], ⟨148, false, (358809/500000)⟩⟩, ⟨.polynomial 44, [104, 66, 42], ⟨349, true, (434243/1000000)⟩⟩, ⟨.polynomial 126, [80, 24, 27], ⟨135, true, (125137/250000)⟩⟩, ⟨.polynomial 148, [75, 74, 99], ⟨358, false, (429583/1000000)⟩⟩, ⟨.polynomial 157, [4, 75, 21], ⟨138, false, (390411/1000000)⟩⟩, ⟨.polynomial 158, [27, 20, 82], ⟨139, true, (5479/12500)⟩⟩, ⟨.polynomial 45, [82, 106, 31], ⟨145, true, (213773/500000)⟩⟩]
def state111 : List Endpoint := [⟨145, true, (213773/500000)⟩, ⟨139, true, (5479/12500)⟩, ⟨138, false, (390411/1000000)⟩, ⟨358, false, (429583/1000000)⟩, ⟨135, true, (125137/250000)⟩, ⟨349, true, (434243/1000000)⟩, ⟨148, false, (358809/500000)⟩, ⟨136, false, (23907/62500)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 46, [33, 105, 24], ⟨148, true, (44973/100000)⟩⟩, ⟨.polynomial 89, [108, 21, 85], ⟨149, true, (110977/250000)⟩⟩, ⟨.polynomial 141, [34, 84, 88], ⟨156, true, (193281/500000)⟩⟩, ⟨.polynomial 135, [35, 84, 31], ⟨158, true, (133141/250000)⟩⟩, ⟨.polynomial 47, [32, 88, 25], ⟨189, true, (60011/125000)⟩⟩, ⟨.polynomial 159, [74, 82], ⟨37, true, (46769/200000)⟩⟩, ⟨.polynomial 149, [10, 86], ⟨136, true, (24991/100000)⟩⟩, ⟨.polynomial 150, [4, 94], ⟨356, true, (141387/1000000)⟩⟩]
def state112 : List Endpoint := [⟨356, true, (141387/1000000)⟩, ⟨136, true, (24991/100000)⟩, ⟨37, true, (46769/200000)⟩, ⟨189, true, (60011/125000)⟩, ⟨158, true, (133141/250000)⟩, ⟨156, true, (193281/500000)⟩, ⟨149, true, (110977/250000)⟩, ⟨148, true, (44973/100000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 127, [62], ⟨123, true, (60913/500000)⟩⟩, ⟨.polynomial 160, [67], ⟨13, true, (4683/50000)⟩⟩, ⟨.polynomial 53, [10], ⟨134, false, (286227/500000)⟩⟩, ⟨.polynomial 53, [19], ⟨145, false, (563391/1000000)⟩⟩, ⟨.polynomial 54, [21], ⟨135, false, (636921/1000000)⟩⟩, ⟨.polynomial 54, [17], ⟨345, false, (124863/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [115, 126, 131, 45, 129, 44, 121], ⟨167, true, (2131/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [114, 126, 57, 86, 83, 68, 59], ⟨357, true, (21439/100000)⟩⟩]
def state113 : List Endpoint := [⟨357, true, (21439/100000)⟩, ⟨167, true, (2131/20000)⟩, ⟨345, false, (124863/250000)⟩, ⟨135, false, (636921/1000000)⟩, ⟨145, false, (563391/1000000)⟩, ⟨134, false, (286227/500000)⟩, ⟨13, true, (4683/50000)⟩, ⟨123, true, (60913/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [115, 127, 58, 87, 72, 129, 66], ⟨378, true, (62909/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [116, 128, 59, 88, 33, 30, 125], ⟨457, true, (22829/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [117, 129, 60, 89, 44, 43, 41], ⟨678, true, (153223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [117, 1, 135, 57, 133, 17, 123], ⟨179, true, (17537/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [116, 69, 57, 132, 133, 129, 71], ⟨368, true, (51617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [111, 127, 96, 133, 66, 129, 123], ⟨569, true, (102923/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,9, false⟩, [117, 2, 133, 52, 74, 23], ⟨379, true, (114311/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [118, 3, 134, 53, 36, 23, 131], ⟨457, true, (58379/250000)⟩⟩]
def state114 : List Endpoint := [⟨457, true, (58379/250000)⟩, ⟨379, true, (114311/1000000)⟩, ⟨569, true, (102923/1000000)⟩, ⟨368, true, (51617/500000)⟩, ⟨179, true, (17537/125000)⟩, ⟨678, true, (153223/1000000)⟩, ⟨457, true, (22829/100000)⟩, ⟨378, true, (62909/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨457, true, (58379/250000)⟩, ⟨379, true, (114311/1000000)⟩, ⟨569, true, (102923/1000000)⟩, ⟨368, true, (51617/500000)⟩, ⟨179, true, (17537/125000)⟩, ⟨678, true, (153223/1000000)⟩, ⟨378, true, (62909/500000)⟩, ⟨357, true, (21439/100000)⟩, ⟨167, true, (2131/20000)⟩, ⟨345, false, (124863/250000)⟩, ⟨135, false, (636921/1000000)⟩, ⟨145, false, (563391/1000000)⟩, ⟨134, false, (286227/500000)⟩, ⟨13, true, (4683/50000)⟩, ⟨123, true, (60913/500000)⟩, ⟨356, true, (141387/1000000)⟩, ⟨136, true, (24991/100000)⟩, ⟨37, true, (46769/200000)⟩, ⟨189, true, (60011/125000)⟩, ⟨158, true, (133141/250000)⟩, ⟨156, true, (193281/500000)⟩, ⟨149, true, (110977/250000)⟩, ⟨148, true, (44973/100000)⟩, ⟨145, true, (213773/500000)⟩, ⟨138, false, (390411/1000000)⟩, ⟨358, false, (429583/1000000)⟩, ⟨135, true, (125137/250000)⟩, ⟨349, true, (434243/1000000)⟩, ⟨148, false, (358809/500000)⟩, ⟨134, true, (436609/1000000)⟩, ⟨345, true, (363079/1000000)⟩, ⟨125, true, (23639/50000)⟩, ⟨249, true, (508231/1000000)⟩, ⟨124, true, (18717/40000)⟩, ⟨89, true, (127087/250000)⟩, ⟨48, true, (226187/500000)⟩, ⟨29, true, (109273/250000)⟩, ⟨25, true, (245693/500000)⟩, ⟨24, true, (223481/500000)⟩, ⟨479, true, (10629/50000)⟩, ⟨248, true, (171409/1000000)⟩, ⟨178, true, (94423/500000)⟩, ⟨137, true, (93383/500000)⟩, ⟨127, true, (193533/1000000)⟩, ⟨157, true, (54987/500000)⟩, ⟨146, true, (106151/1000000)⟩, ⟨28, true, (145249/1000000)⟩, ⟨257, true, (169273/1000000)⟩, ⟨256, true, (44627/200000)⟩, ⟨289, true, (339063/1000000)⟩, ⟨258, true, (85349/250000)⟩, ⟨234, false, (202021/500000)⟩, ⟨359, true, (73343/500000)⟩, ⟨259, true, (78351/500000)⟩, ⟨128, true, (86639/500000)⟩, ⟨589, true, (137057/1000000)⟩, ⟨456, true, (32897/250000)⟩, ⟨389, true, (169527/1000000)⟩, ⟨235, true, (22451/125000)⟩, ⟨234, true, (60913/500000)⟩, ⟨138, true, (22609/200000)⟩, ⟨38, true, (1681/15625)⟩, ⟨18, true, (20207/200000)⟩, ⟨14, true, (15211/100000)⟩, ⟨347, true, (366451/1000000)⟩, ⟨247, true, (199487/500000)⟩, ⟨56, true, (41591/100000)⟩, ⟨35, true, (525009/1000000)⟩, ⟨34, true, (106497/250000)⟩, ⟨367, true, (180451/1000000)⟩, ⟨347, false, (230713/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 44, 51, 52, 53, 54, 56, 57, 58, 59, 61, 63, 64, 65, 68, 69, 70, 71, 73, 74, 77, 78, 79, 80, 81, 83, 86, 89, 91, 92, 93, 97, 101, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [74, 4, 90, 43, 48, 20, 2], ⟨567, true, (178053/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [75, 5, 91, 44, 51, 20, 56], ⟨578, true, (15673/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [76, 6, 92, 45, 51, 20], ⟨789, true, (32043/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [12, 59, 18, 92, 13, 14], ⟨156, false, (497509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [16, 49, 20, 93, 13, 30], ⟨356, false, (12219/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [17, 50, 21, 94, 17], ⟨136, false, (373303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [18, 51, 22, 95, 36, 29], ⟨456, true, (8549/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [19, 52, 23, 96, 34, 28], ⟨469, true, (76319/500000)⟩⟩]
def state115 : List Endpoint := [⟨469, true, (76319/500000)⟩, ⟨456, true, (8549/62500)⟩, ⟨136, false, (373303/1000000)⟩, ⟨356, false, (12219/50000)⟩, ⟨156, false, (497509/1000000)⟩, ⟨789, true, (32043/200000)⟩, ⟨578, true, (15673/62500)⟩, ⟨567, true, (178053/1000000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,8, true⟩, [20, 53, 24, 97, 68, 36], ⟨168, false, (111751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [79, 94, 78, 98, 22, 72, 103], ⟨16, true, (116249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [20, 54, 52, 17, 20], ⟨137, false, (312557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [21, 55, 53, 18, 36, 35], ⟨378, false, (21389/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [23, 56, 98, 12, 108, 78, 2], ⟨67, true, (155939/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [24, 57, 99, 13, 53, 63, 67], ⟨278, true, (200243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 58, 100, 14, 23, 26], ⟨347, false, (448661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [26, 59, 101, 15, 26], ⟨457, false, (360417/1000000)⟩⟩]
def state116 : List Endpoint := [⟨457, false, (360417/1000000)⟩, ⟨347, false, (448661/1000000)⟩, ⟨278, true, (200243/1000000)⟩, ⟨67, true, (155939/1000000)⟩, ⟨378, false, (21389/62500)⟩, ⟨137, false, (312557/1000000)⟩, ⟨16, true, (116249/1000000)⟩, ⟨168, false, (111751/250000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [89, 98, 100, 9, 54, 53, 62], ⟨26, true, (67603/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [90, 99, 101, 10, 85, 84, 78], ⟨36, true, (15609/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [91, 100, 102, 11, 77, 76, 110], ⟨236, true, (115301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [92, 101, 103, 12, 52, 50, 73], ⟨126, true, (144033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [93, 102, 104, 13, 85, 67, 6], ⟨267, true, (4449/20000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [94, 103, 105, 14, 53, 74, 70], ⟨269, true, (55287/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [95, 104, 106, 15, 51, 48, 82], ⟨136, true, (250421/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [96, 105, 107, 16, 87, 30, 29], ⟨367, true, (189419/1000000)⟩⟩]
def state117 : List Endpoint := [⟨367, true, (189419/1000000)⟩, ⟨136, true, (250421/1000000)⟩, ⟨269, true, (55287/200000)⟩, ⟨267, true, (4449/20000)⟩, ⟨126, true, (144033/500000)⟩, ⟨236, true, (115301/1000000)⟩, ⟨36, true, (15609/62500)⟩, ⟨26, true, (67603/250000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨367, true, (189419/1000000)⟩, ⟨136, true, (250421/1000000)⟩, ⟨269, true, (55287/200000)⟩, ⟨267, true, (4449/20000)⟩, ⟨126, true, (144033/500000)⟩, ⟨236, true, (115301/1000000)⟩, ⟨36, true, (15609/62500)⟩, ⟨26, true, (67603/250000)⟩, ⟨457, false, (360417/1000000)⟩, ⟨347, false, (448661/1000000)⟩, ⟨67, true, (155939/1000000)⟩, ⟨378, false, (21389/62500)⟩, ⟨137, false, (312557/1000000)⟩, ⟨168, false, (111751/250000)⟩, ⟨469, true, (76319/500000)⟩, ⟨456, true, (8549/62500)⟩, ⟨136, false, (373303/1000000)⟩, ⟨356, false, (12219/50000)⟩, ⟨156, false, (497509/1000000)⟩, ⟨789, true, (32043/200000)⟩, ⟨578, true, (15673/62500)⟩, ⟨567, true, (178053/1000000)⟩, ⟨457, true, (58379/250000)⟩, ⟨379, true, (114311/1000000)⟩, ⟨368, true, (51617/500000)⟩, ⟨179, true, (17537/125000)⟩, ⟨678, true, (153223/1000000)⟩, ⟨378, true, (62909/500000)⟩, ⟨357, true, (21439/100000)⟩, ⟨167, true, (2131/20000)⟩, ⟨345, false, (124863/250000)⟩, ⟨135, false, (636921/1000000)⟩, ⟨145, false, (563391/1000000)⟩, ⟨134, false, (286227/500000)⟩, ⟨13, true, (4683/50000)⟩, ⟨123, true, (60913/500000)⟩, ⟨356, true, (141387/1000000)⟩, ⟨37, true, (46769/200000)⟩, ⟨148, true, (44973/100000)⟩, ⟨349, true, (434243/1000000)⟩, ⟨89, true, (127087/250000)⟩, ⟨48, true, (226187/500000)⟩, ⟨29, true, (109273/250000)⟩, ⟨24, true, (223481/500000)⟩, ⟨479, true, (10629/50000)⟩, ⟨178, true, (94423/500000)⟩, ⟨137, true, (93383/500000)⟩, ⟨127, true, (193533/1000000)⟩, ⟨157, true, (54987/500000)⟩, ⟨146, true, (106151/1000000)⟩, ⟨257, true, (169273/1000000)⟩, ⟨234, false, (202021/500000)⟩, ⟨359, true, (73343/500000)⟩, ⟨389, true, (169527/1000000)⟩, ⟨235, true, (22451/125000)⟩, ⟨18, true, (20207/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 46, 51, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 71, 75, 76, 81, 82, 86, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [58, 67, 69, 15, 39, 52, 53], ⟨369, true, (208731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [59, 68, 70, 16, 45, 67, 20], ⟨679, true, (135201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [59, 27, 46, 73, 45, 84, 44], ⟨27, true, (234873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 28, 47, 74, 44, 58, 43], ⟨78, true, (63121/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [61, 29, 48, 75, 61], ⟨479, false, (171143/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [23, 34, 26, 53, 59, 40, 10], ⟨237, true, (8213/62500)⟩⟩, ⟨.polynomial 0, [13, 87, 82], ⟨24, true, (114103/250000)⟩⟩, ⟨.polynomial 56, [4, 87, 57], ⟨25, true, (248573/500000)⟩⟩]
def state118 : List Endpoint := [⟨25, true, (248573/500000)⟩, ⟨24, true, (114103/250000)⟩, ⟨237, true, (8213/62500)⟩, ⟨479, false, (171143/500000)⟩, ⟨78, true, (63121/250000)⟩, ⟨27, true, (234873/1000000)⟩, ⟨679, true, (135201/1000000)⟩, ⟨369, true, (208731/1000000)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 1, [14, 89, 82], ⟨34, true, (13617/31250)⟩⟩, ⟨.polynomial 58, [46, 89, 37], ⟨35, true, (108247/200000)⟩⟩, ⟨.polynomial 61, [90, 20, 31], ⟨56, true, (26687/62500)⟩⟩, ⟨.polynomial 62, [91, 7, 31], ⟨58, true, (149063/250000)⟩⟩, ⟨.polynomial 113, [88, 16, 61], ⟨124, true, (487217/1000000)⟩⟩, ⟨.polynomial 65, [89, 15, 27], ⟨249, true, (522073/1000000)⟩⟩, ⟨.polynomial 2, [61, 89, 39], ⟨129, true, (426829/1000000)⟩⟩, ⟨.polynomial 95, [89, 51, 30], ⟨345, true, (371171/1000000)⟩⟩]
def state119 : List Endpoint := [⟨345, true, (371171/1000000)⟩, ⟨129, true, (426829/1000000)⟩, ⟨249, true, (522073/1000000)⟩, ⟨124, true, (487217/1000000)⟩, ⟨58, true, (149063/250000)⟩, ⟨56, true, (26687/62500)⟩, ⟨35, true, (108247/200000)⟩, ⟨34, true, (13617/31250)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 151, [90, 17, 65], ⟨134, true, (112393/250000)⟩⟩, ⟨.polynomial 66, [91, 17, 87], ⟨347, true, (375419/1000000)⟩⟩, ⟨.polynomial 67, [92, 17, 32], ⟨349, true, (454369/1000000)⟩⟩, ⟨.polynomial 114, [47, 65, 67], ⟨135, true, (51113/100000)⟩⟩, ⟨.polynomial 68, [66, 43, 45], ⟨139, true, (441373/1000000)⟩⟩, ⟨.polynomial 69, [43, 92, 69], ⟨145, true, (43649/100000)⟩⟩, ⟨.polynomial 96, [37, 91, 89], ⟨458, true, (10087/31250)⟩⟩, ⟨.polynomial 97, [94, 67, 48], ⟨149, true, (111469/250000)⟩⟩]
def state120 : List Endpoint := [⟨149, true, (111469/250000)⟩, ⟨458, true, (10087/31250)⟩, ⟨145, true, (43649/100000)⟩, ⟨139, true, (441373/1000000)⟩, ⟨135, true, (51113/100000)⟩, ⟨349, true, (454369/1000000)⟩, ⟨347, true, (375419/1000000)⟩, ⟨134, true, (112393/250000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 70, [94, 93, 50], ⟨478, true, (339223/1000000)⟩⟩, ⟨.polynomial 71, [73, 46, 54], ⟨156, true, (394577/1000000)⟩⟩, ⟨.polynomial 72, [74, 46, 71], ⟨158, true, (137397/250000)⟩⟩, ⟨.polynomial 115, [56, 52, 25], ⟨169, true, (382047/1000000)⟩⟩, ⟨.polynomial 144, [111, 101, 19, 105, 79], ⟨38, true, (121703/1000000)⟩⟩, ⟨.polynomial 116, [64, 102, 106, 12, 80], ⟨138, true, (131521/1000000)⟩⟩, ⟨.polynomial 153, [24, 103, 107, 12, 41], ⟨234, true, (137731/1000000)⟩⟩, ⟨.polynomial 74, [66, 67, 36, 11, 47], ⟨235, true, (51003/250000)⟩⟩]
def state121 : List Endpoint := [⟨235, true, (51003/250000)⟩, ⟨234, true, (137731/1000000)⟩, ⟨138, true, (131521/1000000)⟩, ⟨38, true, (121703/1000000)⟩, ⟨169, true, (382047/1000000)⟩, ⟨158, true, (137397/250000)⟩, ⟨156, true, (394577/1000000)⟩, ⟨478, true, (339223/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 98, [67, 31, 37, 11, 48], ⟨239, true, (51111/250000)⟩⟩, ⟨.polynomial 75, [13, 57, 69, 3, 49], ⟨358, true, (95581/500000)⟩⟩, ⟨.polynomial 76, [4, 33, 13, 58, 50], ⟨389, true, (195597/1000000)⟩⟩, ⟨.polynomial 100, [109, 11, 16, 84, 68], ⟨469, true, (15669/100000)⟩⟩, ⟨.polynomial 161, [26, 103, 25, 2, 97], ⟨356, true, (150553/1000000)⟩⟩, ⟨.polynomial 154, [14, 103, 109, 57, 45], ⟨589, true, (36999/250000)⟩⟩, ⟨.polynomial 162, [72, 109, 117, 21, 50], ⟨14, true, (40409/250000)⟩⟩, ⟨.polynomial 163, [0, 107, 117, 17, 96], ⟨15, true, (48321/500000)⟩⟩]
def state122 : List Endpoint := [⟨15, true, (48321/500000)⟩, ⟨14, true, (40409/250000)⟩, ⟨589, true, (36999/250000)⟩, ⟨356, true, (150553/1000000)⟩, ⟨469, true, (15669/100000)⟩, ⟨389, true, (195597/1000000)⟩, ⟨358, true, (95581/500000)⟩, ⟨239, true, (51111/250000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def kept123 : List Endpoint := [⟨15, true, (48321/500000)⟩, ⟨14, true, (40409/250000)⟩, ⟨589, true, (36999/250000)⟩, ⟨356, true, (150553/1000000)⟩, ⟨469, true, (15669/100000)⟩, ⟨389, true, (195597/1000000)⟩, ⟨358, true, (95581/500000)⟩, ⟨239, true, (51111/250000)⟩, ⟨235, true, (51003/250000)⟩, ⟨234, true, (137731/1000000)⟩, ⟨138, true, (131521/1000000)⟩, ⟨38, true, (121703/1000000)⟩, ⟨169, true, (382047/1000000)⟩, ⟨158, true, (137397/250000)⟩, ⟨156, true, (394577/1000000)⟩, ⟨478, true, (339223/1000000)⟩, ⟨149, true, (111469/250000)⟩, ⟨145, true, (43649/100000)⟩, ⟨139, true, (441373/1000000)⟩, ⟨135, true, (51113/100000)⟩, ⟨349, true, (454369/1000000)⟩, ⟨347, true, (375419/1000000)⟩, ⟨134, true, (112393/250000)⟩, ⟨345, true, (371171/1000000)⟩, ⟨129, true, (426829/1000000)⟩, ⟨249, true, (522073/1000000)⟩, ⟨124, true, (487217/1000000)⟩, ⟨58, true, (149063/250000)⟩, ⟨56, true, (26687/62500)⟩, ⟨35, true, (108247/200000)⟩, ⟨34, true, (13617/31250)⟩, ⟨25, true, (248573/500000)⟩, ⟨24, true, (114103/250000)⟩, ⟨479, false, (171143/500000)⟩, ⟨78, true, (63121/250000)⟩, ⟨27, true, (234873/1000000)⟩, ⟨369, true, (208731/1000000)⟩, ⟨367, true, (189419/1000000)⟩, ⟨136, true, (250421/1000000)⟩, ⟨267, true, (4449/20000)⟩, ⟨236, true, (115301/1000000)⟩, ⟨347, false, (448661/1000000)⟩, ⟨168, false, (111751/250000)⟩, ⟨136, false, (373303/1000000)⟩, ⟨356, false, (12219/50000)⟩, ⟨156, false, (497509/1000000)⟩, ⟨567, true, (178053/1000000)⟩, ⟨457, true, (58379/250000)⟩, ⟨368, true, (51617/500000)⟩, ⟨179, true, (17537/125000)⟩, ⟨378, true, (62909/500000)⟩, ⟨357, true, (21439/100000)⟩, ⟨167, true, (2131/20000)⟩, ⟨345, false, (124863/250000)⟩, ⟨135, false, (636921/1000000)⟩, ⟨145, false, (563391/1000000)⟩, ⟨134, false, (286227/500000)⟩, ⟨123, true, (60913/500000)⟩, ⟨37, true, (46769/200000)⟩, ⟨148, true, (44973/100000)⟩, ⟨146, true, (106151/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked123 : references state122 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 41, 43, 45, 49, 53, 56, 57, 58, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 89, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept123 := by decide +kernel

def steps123 : List Step := [⟨.polynomial 138, [57, 59, 26, 10, 56], ⟨128, true, (103823/500000)⟩⟩, ⟨.polynomial 164, [79, 15, 4, 61, 44], ⟨456, true, (14111/100000)⟩⟩, ⟨.polynomial 165, [80, 74, 50, 0, 46], ⟨468, true, (95001/1000000)⟩⟩, ⟨.polynomial 166, [47, 45, 41, 75, 17], ⟨368, false, (54457/250000)⟩⟩, ⟨.polynomial 139, [11, 53, 83, 22, 68], ⟨379, true, (121147/1000000)⟩⟩, ⟨.polynomial 118, [30, 76, 84, 81, 38], ⟨259, true, (41779/250000)⟩⟩, ⟨.polynomial 130, [26, 77, 1, 82, 39], ⟨359, true, (156369/1000000)⟩⟩, ⟨.polynomial 145, [80, 65, 25, 91, 0, 90, 61], ⟨79, true, (7589/62500)⟩⟩]
def state123 : List Endpoint := [⟨79, true, (7589/62500)⟩, ⟨359, true, (156369/1000000)⟩, ⟨259, true, (41779/250000)⟩, ⟨379, true, (121147/1000000)⟩, ⟨368, false, (54457/250000)⟩, ⟨468, true, (95001/1000000)⟩, ⟨456, true, (14111/100000)⟩, ⟨128, true, (103823/500000)⟩] ++ kept123
theorem checked123 : replayWithCorners facts clauses kept123 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 167, [37, 88, 11, 40, 36, 17, 73], ⟨36, true, (128883/500000)⟩⟩, ⟨.polynomial 140, [52, 74, 28, 89, 12, 35, 23], ⟨234, false, (346427/1000000)⟩⟩, ⟨.polynomial 140, [29, 90, 24, 19, 13, 36, 75], ⟨136, true, (6349/25000)⟩⟩, ⟨.polynomial 140, [30, 91, 25, 20, 14, 37, 54], ⟨245, true, (469411/1000000)⟩⟩, ⟨.polynomial 121, [27, 52, 62, 92, 89, 51, 53], ⟨268, true, (79683/500000)⟩⟩, ⟨.polynomial 81, [32, 0, 27, 94, 16, 12, 56], ⟨258, true, (50031/125000)⟩⟩, ⟨.polynomial 122, [26, 95, 50, 13, 32, 1, 57], ⟨289, true, (99927/250000)⟩⟩, ⟨.polynomial 155, [16, 66, 90, 44, 98, 38, 69], ⟨47, true, (11727/62500)⟩⟩]
def state124 : List Endpoint := [⟨47, true, (11727/62500)⟩, ⟨289, true, (99927/250000)⟩, ⟨258, true, (50031/125000)⟩, ⟨268, true, (79683/500000)⟩, ⟨245, true, (469411/1000000)⟩, ⟨136, true, (6349/25000)⟩, ⟨234, false, (346427/1000000)⟩, ⟨36, true, (128883/500000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 83, [24, 76, 19, 42, 56, 33, 72], ⟨256, true, (126941/500000)⟩⟩, ⟨.polynomial 22, [88, 43, 96, 34, 11, 92, 79], ⟨257, true, (141/800)⟩⟩, ⟨.polynomial 105, [104, 22, 42, 103, 100, 98, 86], ⟨146, true, (27327/250000)⟩⟩, ⟨.polynomial 168, [28, 91, 96, 2, 100, 17, 63], ⟨248, true, (20273/100000)⟩⟩, ⟨.polynomial 85, [106, 91, 44, 104, 102, 2, 88], ⟨157, true, (112469/1000000)⟩⟩, ⟨.polynomial 27, [53, 93, 101, 48, 106, 7, 84], ⟨26, true, (280699/1000000)⟩⟩, ⟨.polynomial 169, [48, 94, 3, 8, 102, 35, 85], ⟨126, true, (145597/500000)⟩⟩, ⟨.polynomial 132, [55, 2, 11, 106, 54, 98, 90], ⟨127, true, (204669/1000000)⟩⟩]
def state125 : List Endpoint := [⟨127, true, (204669/1000000)⟩, ⟨126, true, (145597/500000)⟩, ⟨26, true, (280699/1000000)⟩, ⟨157, true, (112469/1000000)⟩, ⟨248, true, (20273/100000)⟩, ⟨146, true, (27327/250000)⟩, ⟨257, true, (141/800)⟩, ⟨256, true, (126941/500000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.polynomial 133, [54, 3, 47, 107, 53, 99, 91], ⟨137, true, (97001/500000)⟩⟩, ⟨.polynomial 170, [97, 0, 73, 4, 31, 77, 69], ⟨178, true, (40937/200000)⟩⟩, ⟨.polynomial 30, [43, 74, 45, 23, 48, 98, 79], ⟨168, true, (135577/500000)⟩⟩, ⟨.polynomial 107, [100, 24, 43, 99, 103, 0, 82], ⟨689, true, (134043/1000000)⟩⟩, ⟨.polynomial 124, [115, 99, 36, 20, 57, 107, 97], ⟨379, true, (24277/200000)⟩⟩, ⟨.polynomial 86, [52, 78, 46, 0, 51, 100, 83], ⟨479, true, (230589/1000000)⟩⟩, ⟨.polynomial 171, [44, 1, 19, 101, 33, 79, 84], ⟨679, true, (145443/1000000)⟩⟩, ⟨.polynomial 172, [4, 2, 79, 80, 41, 0, 74], ⟨789, true, (178209/1000000)⟩⟩]
def state126 : List Endpoint := [⟨789, true, (178209/1000000)⟩, ⟨679, true, (145443/1000000)⟩, ⟨479, true, (230589/1000000)⟩, ⟨379, true, (24277/200000)⟩, ⟨689, true, (134043/1000000)⟩, ⟨168, true, (135577/500000)⟩, ⟨178, true, (40937/200000)⟩, ⟨137, true, (97001/500000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def kept127 : List Endpoint := [⟨789, true, (178209/1000000)⟩, ⟨479, true, (230589/1000000)⟩, ⟨379, true, (24277/200000)⟩, ⟨689, true, (134043/1000000)⟩, ⟨168, true, (135577/500000)⟩, ⟨178, true, (40937/200000)⟩, ⟨137, true, (97001/500000)⟩, ⟨127, true, (204669/1000000)⟩, ⟨126, true, (145597/500000)⟩, ⟨26, true, (280699/1000000)⟩, ⟨157, true, (112469/1000000)⟩, ⟨248, true, (20273/100000)⟩, ⟨146, true, (27327/250000)⟩, ⟨257, true, (141/800)⟩, ⟨256, true, (126941/500000)⟩, ⟨47, true, (11727/62500)⟩, ⟨289, true, (99927/250000)⟩, ⟨258, true, (50031/125000)⟩, ⟨136, true, (6349/25000)⟩, ⟨234, false, (346427/1000000)⟩, ⟨36, true, (128883/500000)⟩, ⟨79, true, (7589/62500)⟩, ⟨359, true, (156369/1000000)⟩, ⟨259, true, (41779/250000)⟩, ⟨368, false, (54457/250000)⟩, ⟨468, true, (95001/1000000)⟩, ⟨456, true, (14111/100000)⟩, ⟨128, true, (103823/500000)⟩, ⟨15, true, (48321/500000)⟩, ⟨14, true, (40409/250000)⟩, ⟨589, true, (36999/250000)⟩, ⟨356, true, (150553/1000000)⟩, ⟨469, true, (15669/100000)⟩, ⟨389, true, (195597/1000000)⟩, ⟨358, true, (95581/500000)⟩, ⟨239, true, (51111/250000)⟩, ⟨235, true, (51003/250000)⟩, ⟨234, true, (137731/1000000)⟩, ⟨138, true, (131521/1000000)⟩, ⟨38, true, (121703/1000000)⟩, ⟨347, true, (375419/1000000)⟩, ⟨58, true, (149063/250000)⟩, ⟨56, true, (26687/62500)⟩, ⟨35, true, (108247/200000)⟩, ⟨78, true, (63121/250000)⟩, ⟨27, true, (234873/1000000)⟩, ⟨369, true, (208731/1000000)⟩, ⟨367, true, (189419/1000000)⟩, ⟨267, true, (4449/20000)⟩, ⟨347, false, (448661/1000000)⟩, ⟨156, false, (497509/1000000)⟩, ⟨567, true, (178053/1000000)⟩, ⟨457, true, (58379/250000)⟩, ⟨179, true, (17537/125000)⟩, ⟨357, true, (21439/100000)⟩, ⟨167, true, (2131/20000)⟩, ⟨134, false, (286227/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked127 : references state126 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 53, 59, 60, 61, 66, 67, 68, 69, 71, 73, 77, 78, 79, 81, 83, 84, 88, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept127 := by decide +kernel

def steps127 : List Step := [⟨.polynomial 31, [9, 81, 76], ⟨24, true, (466699/1000000)⟩⟩, ⟨.polynomial 32, [46, 81, 14], ⟨25, true, (504123/1000000)⟩⟩, ⟨.polynomial 33, [47, 23, 77], ⟨29, true, (449297/1000000)⟩⟩, ⟨.polynomial 34, [23, 84, 77], ⟨34, true, (221883/500000)⟩⟩, ⟨.polynomial 87, [19, 84, 56], ⟨45, true, (128537/250000)⟩⟩, ⟨.polynomial 38, [81, 19, 31], ⟨245, true, (60999/125000)⟩⟩, ⟨.polynomial 125, [82, 14, 18], ⟨124, true, (246751/500000)⟩⟩, ⟨.polynomial 88, [20, 14, 17], ⟨125, true, (123347/250000)⟩⟩]
def state127 : List Endpoint := [⟨125, true, (123347/250000)⟩, ⟨124, true, (246751/500000)⟩, ⟨245, true, (60999/125000)⟩, ⟨45, true, (128537/250000)⟩, ⟨34, true, (221883/500000)⟩, ⟨29, true, (449297/1000000)⟩, ⟨25, true, (504123/1000000)⟩, ⟨24, true, (466699/1000000)⟩] ++ kept127
theorem checked127 : replayWithCorners facts clauses kept127 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.polynomial 42, [82, 39, 34], ⟨345, true, (384663/1000000)⟩⟩, ⟨.polynomial 147, [83, 27, 21], ⟨134, true, (114067/250000)⟩⟩, ⟨.polynomial 147, [66, 84, 22], ⟨136, false, (185073/500000)⟩⟩, ⟨.polynomial 44, [85, 57, 43], ⟨349, true, (458421/1000000)⟩⟩, ⟨.polynomial 126, [66, 18, 22], ⟨135, true, (520861/1000000)⟩⟩, ⟨.polynomial 157, [2, 37, 17], ⟨138, false, (15841/50000)⟩⟩, ⟨.polynomial 158, [20, 16, 67], ⟨139, true, (455683/1000000)⟩⟩, ⟨.polynomial 45, [67, 86, 25], ⟨145, true, (87797/200000)⟩⟩]
def state128 : List Endpoint := [⟨145, true, (87797/200000)⟩, ⟨139, true, (455683/1000000)⟩, ⟨138, false, (15841/50000)⟩, ⟨135, true, (520861/1000000)⟩, ⟨349, true, (458421/1000000)⟩, ⟨136, false, (185073/500000)⟩, ⟨134, true, (114067/250000)⟩, ⟨345, true, (384663/1000000)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def steps129 : List Step := [⟨.polynomial 46, [28, 41, 20], ⟨148, true, (475463/1000000)⟩⟩, ⟨.polynomial 89, [88, 18, 70], ⟨149, true, (92777/200000)⟩⟩, ⟨.polynomial 141, [28, 69, 73], ⟨156, true, (24817/62500)⟩⟩, ⟨.polynomial 47, [24, 72, 19], ⟨189, true, (52319/100000)⟩⟩, ⟨.polynomial 159, [16, 69], ⟨37, true, (249141/1000000)⟩⟩, ⟨.polynomial 149, [8, 71], ⟨136, true, (133777/500000)⟩⟩, ⟨.polynomial 127, [59], ⟨123, true, (137731/1000000)⟩⟩, ⟨.polynomial 160, [51], ⟨13, true, (48321/500000)⟩⟩]
def state129 : List Endpoint := [⟨13, true, (48321/500000)⟩, ⟨123, true, (137731/1000000)⟩, ⟨136, true, (133777/500000)⟩, ⟨37, true, (249141/1000000)⟩, ⟨189, true, (52319/100000)⟩, ⟨156, true, (24817/62500)⟩, ⟨149, true, (92777/200000)⟩, ⟨148, true, (475463/1000000)⟩] ++ state128
theorem checked129 : replayWithCorners facts clauses state128 steps129 = some state129 := by
  decide +kernel

def steps130 : List Step := [⟨.polynomial 53, [8], ⟨134, false, (112203/200000)⟩⟩, ⟨.polynomial 53, [15], ⟨145, false, (135933/250000)⟩⟩, ⟨.polynomial 54, [17], ⟨135, false, (615337/1000000)⟩⟩, ⟨.polynomial 54, [14], ⟨345, false, (479139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,5, false⟩, [94, 104, 109, 37, 26, 89], ⟨256, false, (436053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [95, 105, 110, 38, 108, 36, 100], ⟨167, true, (108051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [94, 105, 51, 75, 73, 66, 52], ⟨357, true, (57151/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,8, false⟩, [95, 106, 52, 76, 70, 108, 64], ⟨378, true, (139503/1000000)⟩⟩]
def state130 : List Endpoint := [⟨378, true, (139503/1000000)⟩, ⟨357, true, (57151/250000)⟩, ⟨167, true, (108051/1000000)⟩, ⟨256, false, (436053/1000000)⟩, ⟨345, false, (479139/1000000)⟩, ⟨135, false, (615337/1000000)⟩, ⟨145, false, (135933/250000)⟩, ⟨134, false, (112203/200000)⟩] ++ state129
theorem checked130 : replayWithCorners facts clauses state129 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [96, 107, 53, 77, 27, 26, 104], ⟨457, true, (122187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [97, 108, 54, 78, 74, 50, 63], ⟨578, true, (136819/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 1, 114, 49, 112, 16, 103], ⟨179, true, (35747/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,4, true⟩, [97, 1, 79, 115, 101, 96, 46], ⟨247, false, (297639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [97, 62, 50, 112, 113, 109, 70], ⟨368, true, (10623/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [1, 107, 85, 113, 60, 109, 104], ⟨569, true, (104579/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,9, false⟩, [98, 3, 113, 45, 73, 23], ⟨379, true, (24883/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [99, 4, 114, 46, 33, 23, 111], ⟨457, true, (61757/250000)⟩⟩]
def state131 : List Endpoint := [⟨457, true, (61757/250000)⟩, ⟨379, true, (24883/200000)⟩, ⟨569, true, (104579/1000000)⟩, ⟨368, true, (10623/100000)⟩, ⟨247, false, (297639/500000)⟩, ⟨179, true, (35747/250000)⟩, ⟨578, true, (136819/500000)⟩, ⟨457, true, (122187/500000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def kept132 : List Endpoint := [⟨457, true, (61757/250000)⟩, ⟨379, true, (24883/200000)⟩, ⟨569, true, (104579/1000000)⟩, ⟨368, true, (10623/100000)⟩, ⟨179, true, (35747/250000)⟩, ⟨378, true, (139503/1000000)⟩, ⟨357, true, (57151/250000)⟩, ⟨167, true, (108051/1000000)⟩, ⟨256, false, (436053/1000000)⟩, ⟨345, false, (479139/1000000)⟩, ⟨135, false, (615337/1000000)⟩, ⟨145, false, (135933/250000)⟩, ⟨134, false, (112203/200000)⟩, ⟨13, true, (48321/500000)⟩, ⟨123, true, (137731/1000000)⟩, ⟨136, true, (133777/500000)⟩, ⟨37, true, (249141/1000000)⟩, ⟨189, true, (52319/100000)⟩, ⟨156, true, (24817/62500)⟩, ⟨149, true, (92777/200000)⟩, ⟨148, true, (475463/1000000)⟩, ⟨145, true, (87797/200000)⟩, ⟨138, false, (15841/50000)⟩, ⟨135, true, (520861/1000000)⟩, ⟨349, true, (458421/1000000)⟩, ⟨134, true, (114067/250000)⟩, ⟨345, true, (384663/1000000)⟩, ⟨125, true, (123347/250000)⟩, ⟨124, true, (246751/500000)⟩, ⟨34, true, (221883/500000)⟩, ⟨29, true, (449297/1000000)⟩, ⟨24, true, (466699/1000000)⟩, ⟨479, true, (230589/1000000)⟩, ⟨689, true, (134043/1000000)⟩, ⟨168, true, (135577/500000)⟩, ⟨137, true, (97001/500000)⟩, ⟨127, true, (204669/1000000)⟩, ⟨157, true, (112469/1000000)⟩, ⟨146, true, (27327/250000)⟩, ⟨257, true, (141/800)⟩, ⟨256, true, (126941/500000)⟩, ⟨47, true, (11727/62500)⟩, ⟨289, true, (99927/250000)⟩, ⟨234, false, (346427/1000000)⟩, ⟨359, true, (156369/1000000)⟩, ⟨456, true, (14111/100000)⟩, ⟨128, true, (103823/500000)⟩, ⟨14, true, (40409/250000)⟩, ⟨589, true, (36999/250000)⟩, ⟨356, true, (150553/1000000)⟩, ⟨389, true, (195597/1000000)⟩, ⟨235, true, (51003/250000)⟩, ⟨234, true, (137731/1000000)⟩, ⟨138, true, (131521/1000000)⟩, ⟨38, true, (121703/1000000)⟩, ⟨347, true, (375419/1000000)⟩, ⟨56, true, (26687/62500)⟩, ⟨35, true, (108247/200000)⟩, ⟨367, true, (189419/1000000)⟩, ⟨347, false, (448661/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked132 : references state131 [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 36, 37, 39, 41, 43, 44, 46, 47, 50, 52, 53, 54, 55, 56, 59, 62, 66, 67, 69, 70, 71, 73, 76, 77, 78, 79, 80, 82, 83, 87, 89, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept132 := by decide +kernel

def steps132 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [63, 4, 77, 36, 40, 18, 2], ⟨567, true, (188929/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [64, 5, 78, 37, 43, 18], ⟨789, true, (183831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [11, 47, 51, 78, 12, 13], ⟨156, false, (236701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [15, 41, 18, 79, 12, 26], ⟨356, false, (220013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [16, 42, 19, 80, 16], ⟨136, false, (358707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [17, 43, 20, 81, 31, 26], ⟨456, true, (73859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [18, 44, 21, 82, 81, 26], ⟨468, true, (48469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [19, 45, 22, 83, 31, 26], ⟨469, true, (166217/1000000)⟩⟩]
def state132 : List Endpoint := [⟨469, true, (166217/1000000)⟩, ⟨468, true, (48469/500000)⟩, ⟨456, true, (73859/500000)⟩, ⟨136, false, (358707/1000000)⟩, ⟨356, false, (220013/1000000)⟩, ⟨156, false, (236701/500000)⟩, ⟨789, true, (183831/1000000)⟩, ⟨567, true, (188929/1000000)⟩] ++ kept132
theorem checked132 : replayWithCorners facts clauses kept132 steps132 = some state132 := by
  decide +kernel

def steps133 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [67, 80, 66, 84, 21, 55, 89], ⟨16, true, (30683/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [19, 46, 44, 15, 19], ⟨137, false, (34283/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 47, 83, 10, 93, 66, 1], ⟨67, true, (163633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [22, 48, 84, 11, 20, 23], ⟨347, false, (430967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [74, 82, 5, 6, 41, 69, 66], ⟨36, true, (268409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [75, 83, 6, 7, 65, 64, 92], ⟨236, true, (123997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [76, 84, 7, 8, 42, 41, 60], ⟨126, true, (160207/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [77, 85, 8, 9, 40, 38, 68], ⟨136, true, (54533/200000)⟩⟩]
def state133 : List Endpoint := [⟨136, true, (54533/200000)⟩, ⟨126, true, (160207/500000)⟩, ⟨236, true, (123997/1000000)⟩, ⟨36, true, (268409/1000000)⟩, ⟨347, false, (430967/1000000)⟩, ⟨67, true, (163633/1000000)⟩, ⟨137, false, (34283/125000)⟩, ⟨16, true, (30683/250000)⟩] ++ state132
theorem checked133 : replayWithCorners facts clauses state132 steps133 = some state133 := by
  decide +kernel

def steps134 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [78, 86, 9, 10, 71, 22, 21], ⟨367, true, (12689/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [79, 87, 10, 11, 41, 61, 67], ⟨369, true, (113381/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [80, 88, 11, 12, 50, 87, 16], ⟨679, true, (29491/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [80, 23, 51, 92, 50, 103, 49], ⟨27, true, (60851/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [81, 24, 52, 93, 81], ⟨479, false, (169797/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, true⟩, [18, 28, 20, 58, 31, 70], ⟨357, false, (146467/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 8,9, true⟩, [19, 29, 21, 59, 70, 82, 55], ⟨789, false, (3787/12500)⟩⟩, ⟨.polynomial 56, [3, 105, 62], ⟨25, true, (256327/500000)⟩⟩]
def state134 : List Endpoint := [⟨25, true, (256327/500000)⟩, ⟨789, false, (3787/12500)⟩, ⟨357, false, (146467/500000)⟩, ⟨479, false, (169797/500000)⟩, ⟨27, true, (60851/250000)⟩, ⟨679, true, (29491/200000)⟩, ⟨369, true, (113381/500000)⟩, ⟨367, true, (12689/62500)⟩] ++ state133
theorem checked134 : replayWithCorners facts clauses state133 steps134 = some state134 := by
  decide +kernel

def kept135 : List Endpoint := [⟨25, true, (256327/500000)⟩, ⟨789, false, (3787/12500)⟩, ⟨357, false, (146467/500000)⟩, ⟨479, false, (169797/500000)⟩, ⟨679, true, (29491/200000)⟩, ⟨369, true, (113381/500000)⟩, ⟨367, true, (12689/62500)⟩, ⟨136, true, (54533/200000)⟩, ⟨126, true, (160207/500000)⟩, ⟨236, true, (123997/1000000)⟩, ⟨36, true, (268409/1000000)⟩, ⟨347, false, (430967/1000000)⟩, ⟨67, true, (163633/1000000)⟩, ⟨137, false, (34283/125000)⟩, ⟨469, true, (166217/1000000)⟩, ⟨468, true, (48469/500000)⟩, ⟨456, true, (73859/500000)⟩, ⟨136, false, (358707/1000000)⟩, ⟨356, false, (220013/1000000)⟩, ⟨567, true, (188929/1000000)⟩, ⟨457, true, (61757/250000)⟩, ⟨379, true, (24883/200000)⟩, ⟨368, true, (10623/100000)⟩, ⟨179, true, (35747/250000)⟩, ⟨357, true, (57151/250000)⟩, ⟨167, true, (108051/1000000)⟩, ⟨256, false, (436053/1000000)⟩, ⟨345, false, (479139/1000000)⟩, ⟨135, false, (615337/1000000)⟩, ⟨134, false, (112203/200000)⟩, ⟨123, true, (137731/1000000)⟩, ⟨37, true, (249141/1000000)⟩, ⟨138, false, (15841/50000)⟩, ⟨125, true, (123347/250000)⟩, ⟨479, true, (230589/1000000)⟩, ⟨168, true, (135577/500000)⟩, ⟨137, true, (97001/500000)⟩, ⟨127, true, (204669/1000000)⟩, ⟨157, true, (112469/1000000)⟩, ⟨146, true, (27327/250000)⟩, ⟨47, true, (11727/62500)⟩, ⟨234, false, (346427/1000000)⟩, ⟨356, true, (150553/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked135 : references state134 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 36, 38, 40, 46, 51, 56, 58, 59, 60, 61, 62, 65, 67, 73, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept135 := by decide +kernel

def steps135 : List Step := [⟨.polynomial 1, [10, 64, 57], ⟨34, true, (454409/1000000)⟩⟩, ⟨.polynomial 58, [32, 64, 25], ⟨35, true, (114149/200000)⟩⟩, ⟨.polynomial 60, [42, 65, 22], ⟨45, true, (26383/50000)⟩⟩, ⟨.polynomial 61, [66, 15, 22], ⟨56, true, (222781/500000)⟩⟩, ⟨.polynomial 113, [63, 12, 43], ⟨124, true, (261361/500000)⟩⟩, ⟨.polynomial 2, [42, 63, 28], ⟨129, true, (440657/1000000)⟩⟩, ⟨.polynomial 95, [63, 48, 22], ⟨345, true, (391271/1000000)⟩⟩, ⟨.polynomial 151, [64, 14, 46], ⟨134, true, (474973/1000000)⟩⟩]
def state135 : List Endpoint := [⟨134, true, (474973/1000000)⟩, ⟨345, true, (391271/1000000)⟩, ⟨129, true, (440657/1000000)⟩, ⟨124, true, (261361/500000)⟩, ⟨56, true, (222781/500000)⟩, ⟨45, true, (26383/50000)⟩, ⟨35, true, (114149/200000)⟩, ⟨34, true, (454409/1000000)⟩] ++ kept135
theorem checked135 : replayWithCorners facts clauses kept135 steps135 = some state135 := by
  decide +kernel

def steps136 : List Step := [⟨.polynomial 66, [19, 14, 61], ⟨346, false, (134943/1000000)⟩⟩, ⟨.polynomial 67, [66, 14, 23], ⟨349, true, (485979/1000000)⟩⟩, ⟨.polynomial 114, [34, 46, 48], ⟨135, true, (21403/40000)⟩⟩, ⟨.polynomial 68, [47, 32, 34], ⟨139, true, (92281/200000)⟩⟩, ⟨.polynomial 173, [51, 27, 47], ⟨148, true, (2387/5000)⟩⟩, ⟨.polynomial 97, [67, 47, 36], ⟨149, true, (466577/1000000)⟩⟩, ⟨.polynomial 71, [52, 33, 39], ⟨156, true, (409449/1000000)⟩⟩, ⟨.polynomial 115, [40, 38, 19], ⟨169, true, (199247/500000)⟩⟩]
def state136 : List Endpoint := [⟨169, true, (199247/500000)⟩, ⟨156, true, (409449/1000000)⟩, ⟨149, true, (466577/1000000)⟩, ⟨148, true, (2387/5000)⟩, ⟨139, true, (92281/200000)⟩, ⟨135, true, (21403/40000)⟩, ⟨349, true, (485979/1000000)⟩, ⟨346, false, (134943/1000000)⟩] ++ state135
theorem checked136 : replayWithCorners facts clauses state135 steps136 = some state136 := by
  decide +kernel

def steps137 : List Step := [⟨.polynomial 144, [82, 72, 15, 76, 57], ⟨38, true, (73477/500000)⟩⟩, ⟨.polynomial 116, [47, 73, 77, 9, 49], ⟨234, true, (89927/500000)⟩⟩, ⟨.polynomial 116, [48, 74, 78, 10, 59], ⟨138, true, (164483/1000000)⟩⟩, ⟨.polynomial 174, [1, 7, 49, 9, 48], ⟨239, true, (267229/1000000)⟩⟩, ⟨.polynomial 74, [50, 62, 29, 9, 37], ⟨235, true, (24277/100000)⟩⟩, ⟨.polynomial 175, [51, 43, 81, 28, 53], ⟨236, true, (126219/1000000)⟩⟩, ⟨.polynomial 75, [11, 44, 64, 3, 39], ⟨358, true, (28437/125000)⟩⟩, ⟨.polynomial 176, [5, 9, 18, 13, 52], ⟨249, true, (301193/500000)⟩⟩]
def state137 : List Endpoint := [⟨249, true, (301193/500000)⟩, ⟨358, true, (28437/125000)⟩, ⟨236, true, (126219/1000000)⟩, ⟨235, true, (24277/100000)⟩, ⟨239, true, (267229/1000000)⟩, ⟨138, true, (164483/1000000)⟩, ⟨234, true, (89927/500000)⟩, ⟨38, true, (73477/500000)⟩] ++ state136
theorem checked137 : replayWithCorners facts clauses state136 steps137 = some state137 := by
  decide +kernel

def steps138 : List Step := [⟨.polynomial 161, [22, 75, 20, 1, 70], ⟨356, true, (35241/200000)⟩⟩, ⟨.polynomial 177, [14, 76, 2, 10, 43], ⟨158, true, (40597/62500)⟩⟩, ⟨.polynomial 178, [91, 14, 87, 56, 70], ⟨13, true, (19361/200000)⟩⟩, ⟨.polynomial 162, [0, 81, 89, 19, 40], ⟨14, true, (193883/1000000)⟩⟩, ⟨.polynomial 179, [1, 15, 0, 9, 57], ⟨18, true, (139221/1000000)⟩⟩, ⟨.polynomial 180, [0, 81, 90, 3, 72], ⟨15, true, (13289/125000)⟩⟩, ⟨.polynomial 181, [60, 4, 63, 11, 58], ⟨128, true, (138637/500000)⟩⟩, ⟨.polynomial 182, [0, 15, 25, 66, 74], ⟨126, true, (333301/1000000)⟩⟩]
def state138 : List Endpoint := [⟨126, true, (333301/1000000)⟩, ⟨128, true, (138637/500000)⟩, ⟨15, true, (13289/125000)⟩, ⟨18, true, (139221/1000000)⟩, ⟨14, true, (193883/1000000)⟩, ⟨13, true, (19361/200000)⟩, ⟨158, true, (40597/62500)⟩, ⟨356, true, (35241/200000)⟩] ++ state137
theorem checked138 : replayWithCorners facts clauses state137 steps138 = some state138 := by
  decide +kernel

def steps139 : List Step := [⟨.polynomial 183, [13, 16, 20, 67, 75], ⟨136, true, (138157/500000)⟩⟩, ⟨.polynomial 183, [50, 76, 14, 17, 21], ⟨168, false, (197183/500000)⟩⟩, ⟨.polynomial 184, [12, 19, 2, 9, 51], ⟨256, true, (153899/500000)⟩⟩, ⟨.polynomial 185, [13, 86, 0, 57, 53], ⟨268, true, (12623/62500)⟩⟩, ⟨.polynomial 186, [62, 2, 4, 87, 21], ⟨268, false, (172143/500000)⟩⟩, ⟨.polynomial 164, [94, 22, 12, 76, 54], ⟨456, true, (3197/20000)⟩⟩, ⟨.polynomial 165, [95, 89, 60, 0, 56], ⟨468, true, (29123/250000)⟩⟩, ⟨.polynomial 187, [96, 23, 44, 78, 56], ⟨469, true, (2694/15625)⟩⟩]
def state139 : List Endpoint := [⟨469, true, (2694/15625)⟩, ⟨468, true, (29123/250000)⟩, ⟨456, true, (3197/20000)⟩, ⟨268, false, (172143/500000)⟩, ⟨268, true, (12623/62500)⟩, ⟨256, true, (153899/500000)⟩, ⟨168, false, (197183/500000)⟩, ⟨136, true, (138157/500000)⟩] ++ state138
theorem checked139 : replayWithCorners facts clauses state138 steps139 = some state139 := by
  decide +kernel

def kept140 : List Endpoint := [⟨469, true, (2694/15625)⟩, ⟨468, true, (29123/250000)⟩, ⟨456, true, (3197/20000)⟩, ⟨268, false, (172143/500000)⟩, ⟨268, true, (12623/62500)⟩, ⟨168, false, (197183/500000)⟩, ⟨136, true, (138157/500000)⟩, ⟨128, true, (138637/500000)⟩, ⟨15, true, (13289/125000)⟩, ⟨14, true, (193883/1000000)⟩, ⟨13, true, (19361/200000)⟩, ⟨158, true, (40597/62500)⟩, ⟨356, true, (35241/200000)⟩, ⟨249, true, (301193/500000)⟩, ⟨358, true, (28437/125000)⟩, ⟨235, true, (24277/100000)⟩, ⟨239, true, (267229/1000000)⟩, ⟨234, true, (89927/500000)⟩, ⟨38, true, (73477/500000)⟩, ⟨156, true, (409449/1000000)⟩, ⟨139, true, (92281/200000)⟩, ⟨135, true, (21403/40000)⟩, ⟨349, true, (485979/1000000)⟩, ⟨346, false, (134943/1000000)⟩, ⟨134, true, (474973/1000000)⟩, ⟨345, true, (391271/1000000)⟩, ⟨129, true, (440657/1000000)⟩, ⟨124, true, (261361/500000)⟩, ⟨45, true, (26383/50000)⟩, ⟨35, true, (114149/200000)⟩, ⟨34, true, (454409/1000000)⟩, ⟨25, true, (256327/500000)⟩, ⟨789, false, (3787/12500)⟩, ⟨357, false, (146467/500000)⟩, ⟨479, false, (169797/500000)⟩, ⟨367, true, (12689/62500)⟩, ⟨347, false, (430967/1000000)⟩, ⟨136, false, (358707/1000000)⟩, ⟨356, false, (220013/1000000)⟩, ⟨368, true, (10623/100000)⟩, ⟨179, true, (35747/250000)⟩, ⟨167, true, (108051/1000000)⟩, ⟨345, false, (479139/1000000)⟩, ⟨135, false, (615337/1000000)⟩, ⟨134, false, (112203/200000)⟩, ⟨123, true, (137731/1000000)⟩, ⟨37, true, (249141/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked140 : references state139 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 51, 57, 58, 62, 63, 65, 67, 68, 69, 70, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept140 := by decide +kernel

def steps140 : List Step := [⟨.polynomial 166, [6, 55, 39, 19, 38], ⟨168, true, (157247/500000)⟩⟩, ⟨.polynomial 188, [64, 0, 8, 40, 4], ⟨138, true, (34101/200000)⟩⟩, ⟨.polynomial 139, [18, 42, 63, 22, 50], ⟨379, true, (140937/1000000)⟩⟩, ⟨.polynomial 118, [16, 57, 64, 62, 37], ⟨259, true, (38087/200000)⟩⟩, ⟨.polynomial 130, [26, 58, 1, 63, 38], ⟨359, true, (42921/250000)⟩⟩, ⟨.polynomial 80, [60, 35, 44, 33, 19, 72, 43], ⟨48, true, (108603/200000)⟩⟩, ⟨.polynomial 189, [66, 71, 63, 16, 41, 15, 42], ⟨16, true, (66147/500000)⟩⟩, ⟨.polynomial 145, [63, 53, 27, 73, 2, 72, 50], ⟨79, true, (133337/1000000)⟩⟩]
def state140 : List Endpoint := [⟨79, true, (133337/1000000)⟩, ⟨16, true, (66147/500000)⟩, ⟨48, true, (108603/200000)⟩, ⟨359, true, (42921/250000)⟩, ⟨259, true, (38087/200000)⟩, ⟨379, true, (140937/1000000)⟩, ⟨138, true, (34101/200000)⟩, ⟨168, true, (157247/500000)⟩] ++ kept140
theorem checked140 : replayWithCorners facts clauses kept140 steps140 = some state140 := by
  decide +kernel

def steps141 : List Step := [⟨.polynomial 140, [45, 57, 29, 70, 27, 25, 20], ⟨124, false, (704321/1000000)⟩⟩, ⟨.polynomial 190, [14, 58, 64, 36, 20, 71, 28], ⟨248, false, (398319/1000000)⟩⟩, ⟨.polynomial 81, [31, 14, 29, 73, 22, 17, 47], ⟨258, true, (543629/1000000)⟩⟩, ⟨.polynomial 191, [19, 72, 76, 7, 77, 37, 63], ⟨157, true, (59573/500000)⟩⟩, ⟨.polynomial 13, [14, 10, 67, 36, 13, 33, 49], ⟨458, true, (372893/1000000)⟩⟩, ⟨.polynomial 131, [82, 14, 76, 80, 31, 75, 36], ⟨28, true, (49131/200000)⟩⟩, ⟨.polynomial 105, [82, 14, 40, 81, 78, 76, 66], ⟨146, true, (28521/250000)⟩⟩, ⟨.polynomial 192, [60, 16, 13, 77, 78, 0, 38], ⟨128, true, (315031/1000000)⟩⟩]
def state141 : List Endpoint := [⟨128, true, (315031/1000000)⟩, ⟨146, true, (28521/250000)⟩, ⟨28, true, (49131/200000)⟩, ⟨458, true, (372893/1000000)⟩, ⟨157, true, (59573/500000)⟩, ⟨258, true, (543629/1000000)⟩, ⟨248, false, (398319/1000000)⟩, ⟨124, false, (704321/1000000)⟩] ++ state140
theorem checked141 : replayWithCorners facts clauses state140 steps141 = some state141 := by
  decide +kernel

def kept142 : List Endpoint := [⟨128, true, (315031/1000000)⟩, ⟨28, true, (49131/200000)⟩, ⟨458, true, (372893/1000000)⟩, ⟨157, true, (59573/500000)⟩, ⟨258, true, (543629/1000000)⟩, ⟨248, false, (398319/1000000)⟩, ⟨124, false, (704321/1000000)⟩, ⟨79, true, (133337/1000000)⟩, ⟨16, true, (66147/500000)⟩, ⟨48, true, (108603/200000)⟩, ⟨359, true, (42921/250000)⟩, ⟨138, true, (34101/200000)⟩, ⟨168, true, (157247/500000)⟩, ⟨456, true, (3197/20000)⟩, ⟨158, true, (40597/62500)⟩, ⟨356, true, (35241/200000)⟩, ⟨358, true, (28437/125000)⟩, ⟨235, true, (24277/100000)⟩, ⟨234, true, (89927/500000)⟩, ⟨38, true, (73477/500000)⟩, ⟨156, true, (409449/1000000)⟩, ⟨134, true, (474973/1000000)⟩, ⟨345, true, (391271/1000000)⟩, ⟨124, true, (261361/500000)⟩, ⟨45, true, (26383/50000)⟩, ⟨35, true, (114149/200000)⟩, ⟨34, true, (454409/1000000)⟩, ⟨25, true, (256327/500000)⟩, ⟨789, false, (3787/12500)⟩, ⟨357, false, (146467/500000)⟩, ⟨136, false, (358707/1000000)⟩, ⟨356, false, (220013/1000000)⟩, ⟨368, true, (10623/100000)⟩, ⟨179, true, (35747/250000)⟩, ⟨167, true, (108051/1000000)⟩, ⟨345, false, (479139/1000000)⟩, ⟨135, false, (615337/1000000)⟩, ⟨134, false, (112203/200000)⟩, ⟨123, true, (137731/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩]
theorem retainChecked142 : references state141 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 27, 28, 30, 31, 33, 34, 35, 40, 41, 43, 44, 45, 46, 47, 48, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 66, 67, 69, 70, 71, 74, 77, 79, 81] = some kept142 := by decide +kernel

def steps142 : List Step := [⟨.polynomial 193, [18, 20, 23, 15, 38, 13, 37], ⟨256, true, (66937/200000)⟩⟩, ⟨.polynomial 168, [6, 32, 19, 45, 48, 14, 0], ⟨348, false, (3349/20000)⟩⟩, ⟨.polynomial 194, [29, 14, 6, 10, 3, 22, 42], ⟨126, true, (190377/500000)⟩⟩, ⟨.polynomial 195, [28, 15, 19, 11, 22, 23, 33], ⟨58, true, (752041/1000000)⟩⟩, ⟨.polynomial 196, [21, 16, 20, 1, 51, 24, 34], ⟨258, true, (560481/1000000)⟩⟩, ⟨.polynomial 133, [31, 8, 27, 53, 30, 50, 46], ⟨137, true, (3252/15625)⟩⟩, ⟨.polynomial 170, [50, 0, 38, 9, 22, 40, 37], ⟨178, true, (25723/100000)⟩⟩, ⟨.polynomial 197, [36, 46, 50, 18, 17, 0, 21], ⟨379, false, (8751/40000)⟩⟩]
def state142 : List Endpoint := [⟨379, false, (8751/40000)⟩, ⟨178, true, (25723/100000)⟩, ⟨137, true, (3252/15625)⟩, ⟨258, true, (560481/1000000)⟩, ⟨58, true, (752041/1000000)⟩, ⟨126, true, (190377/500000)⟩, ⟨348, false, (3349/20000)⟩, ⟨256, true, (66937/200000)⟩] ++ kept142
theorem checked142 : replayWithCorners facts clauses kept142 steps142 = some state142 := by
  decide +kernel

def kept143 : List Endpoint := [⟨379, false, (8751/40000)⟩, ⟨258, true, (560481/1000000)⟩, ⟨58, true, (752041/1000000)⟩, ⟨348, false, (3349/20000)⟩, ⟨128, true, (315031/1000000)⟩, ⟨28, true, (49131/200000)⟩, ⟨458, true, (372893/1000000)⟩, ⟨124, false, (704321/1000000)⟩, ⟨79, true, (133337/1000000)⟩, ⟨48, true, (108603/200000)⟩, ⟨158, true, (40597/62500)⟩, ⟨234, true, (89927/500000)⟩, ⟨134, true, (474973/1000000)⟩, ⟨45, true, (26383/50000)⟩, ⟨789, false, (3787/12500)⟩, ⟨179, true, (35747/250000)⟩, ⟨345, false, (479139/1000000)⟩, ⟨135, false, (615337/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked143 : references state142 [0, 3, 4, 6, 8, 9, 10, 14, 15, 17, 22, 26, 29, 32, 36, 41, 43, 44, 48, 50, 51, 54, 55] = some kept143 := by decide +kernel

def steps143 : List Step := [⟨.polynomial 108, [1, 8, 2, 21, 5, 20, 19], ⟨789, true, (12139/50000)⟩⟩, ⟨.polynomial 198, [14, 0, 7, 9, 10, 21, 19], ⟨479, true, (260499/1000000)⟩⟩, ⟨.polynomial 199, [9, 2, 13, 17, 14, 23, 0], ⟨123, false, (16161/50000)⟩⟩, ⟨.polynomial 200, [13, 24, 7, 23, 4, 18, 17], ⟨125, true, (560629/1000000)⟩⟩, ⟨.polynomial 201, [1, 0, 21], ⟨235, false, (47241/125000)⟩⟩, ⟨.polynomial 202, [0, 27, 6], ⟨358, true, (275553/1000000)⟩⟩, ⟨.polynomial 203, [9, 0, 12], ⟨345, true, (120249/250000)⟩⟩]
def state143 : List Endpoint := [⟨345, true, (120249/250000)⟩, ⟨358, true, (275553/1000000)⟩, ⟨235, false, (47241/125000)⟩, ⟨125, true, (560629/1000000)⟩, ⟨123, false, (16161/50000)⟩, ⟨479, true, (260499/1000000)⟩, ⟨789, true, (12139/50000)⟩] ++ kept143
theorem checked143 : replayWithCorners facts clauses kept143 steps143 = some state143 := by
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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hFPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hkept123 := retain_endpoints hstate122 retainChecked123
  have hstate123 := replayWithCorners_sound hs hx hr hkept123 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hkept127 := retain_endpoints hstate126 retainChecked127
  have hstate127 := replayWithCorners_sound hs hx hr hkept127 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  have hstate129 := replayWithCorners_sound hs hx hr hstate128 checked129
  have hstate130 := replayWithCorners_sound hs hx hr hstate129 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  have hkept132 := retain_endpoints hstate131 retainChecked132
  have hstate132 := replayWithCorners_sound hs hx hr hkept132 checked132
  have hstate133 := replayWithCorners_sound hs hx hr hstate132 checked133
  have hstate134 := replayWithCorners_sound hs hx hr hstate133 checked134
  have hkept135 := retain_endpoints hstate134 retainChecked135
  have hstate135 := replayWithCorners_sound hs hx hr hkept135 checked135
  have hstate136 := replayWithCorners_sound hs hx hr hstate135 checked136
  have hstate137 := replayWithCorners_sound hs hx hr hstate136 checked137
  have hstate138 := replayWithCorners_sound hs hx hr hstate137 checked138
  have hstate139 := replayWithCorners_sound hs hx hr hstate138 checked139
  have hkept140 := retain_endpoints hstate139 retainChecked140
  have hstate140 := replayWithCorners_sound hs hx hr hkept140 checked140
  have hstate141 := replayWithCorners_sound hs hx hr hstate140 checked141
  have hkept142 := retain_endpoints hstate141 retainChecked142
  have hstate142 := replayWithCorners_sound hs hx hr hkept142 checked142
  have hkept143 := retain_endpoints hstate142 retainChecked143
  have hstate143 := replayWithCorners_sound hs hx hr hkept143 checked143
  exact false_of_endpoints (index := areaIndex (3,4,5))
    (l := 0) (u := 23) (low := (120249/250000)) (high := (479139/1000000))
    hstate143 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmmmm
