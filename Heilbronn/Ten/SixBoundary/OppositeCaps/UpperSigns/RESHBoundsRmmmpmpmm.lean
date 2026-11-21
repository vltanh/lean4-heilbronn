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

/-! The scalar contradiction of the RE/SH route BoundsRmmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmmpmpmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb17 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (4,1,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(-1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 5 3 1 7 9
def clause : Clause := [[(-1,[137, 459]), (-1,[179, 345]), (-1,[379, 145]), (1,[139, 457])]]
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
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := earSupportTerms (2,3,8,4,9) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 2 3 4 5
def clause : Clause := [[(-1,[234, 579]), (-1,[345, 279]), (-1,[245, 379]), (1,[235, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 8 4 9 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 31, 21], ⟨479, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [75, 49, 73, 52, 10], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [62, 51, 59, 58, 10], ⟨235, true, (29603/250000)⟩⟩, ⟨.polynomial 3, [61, 54, 60, 55, 9], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [73, 55, 71, 58, 22], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [1, 38, 56, 50, 15], ⟨349, true, (73633/250000)⟩⟩, ⟨.polynomial 6, [2, 33, 57, 47, 10], ⟨248, true, (55607/500000)⟩⟩, ⟨.polynomial 7, [79, 37, 69, 62, 14], ⟨14, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (22731/200000)⟩, ⟨248, true, (55607/500000)⟩, ⟨349, true, (73633/250000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨235, true, (29603/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨479, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 44, 54, 50, 7], ⟨237, true, (33301/250000)⟩⟩, ⟨.polynomial 9, [7, 39, 71, 60, 22], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 10, [61, 46, 56, 4, 21], ⟨479, true, (122091/1000000)⟩⟩, ⟨.polynomial 11, [55, 75, 42, 82, 53, 77, 25], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 12, [83, 66, 51, 86, 77, 8, 22], ⟨36, true, (136553/1000000)⟩⟩, ⟨.polynomial 13, [87, 52, 67, 84, 82, 10, 18], ⟨26, true, (132787/1000000)⟩⟩, ⟨.polynomial 14, [47, 73, 63, 57, 65, 53, 24], ⟨369, true, (71839/500000)⟩⟩, ⟨.polynomial 15, [71, 51, 48, 6, 64, 57, 23], ⟨357, true, (66273/500000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (66273/500000)⟩, ⟨369, true, (71839/500000)⟩, ⟨26, true, (132787/1000000)⟩, ⟨36, true, (136553/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨479, true, (122091/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨237, true, (33301/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 49, 37, 61, 52, 51, 19], ⟨457, true, (95697/1000000)⟩⟩, ⟨.polynomial 17, [90, 48, 67, 9, 81, 72, 19], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 18, [89, 49, 2, 10, 82, 62, 20], ⟨37, true, (163323/1000000)⟩⟩, ⟨.polynomial 19, [55, 74, 65, 63, 76, 50, 20], ⟨237, true, (18223/100000)⟩⟩, ⟨.polynomial 20, [40, 75, 66, 52, 67, 51, 21], ⟨267, true, (128681/1000000)⟩⟩, ⟨.polynomial 21, [17, 44, 72, 60, 78, 55, 25], ⟨256, true, (477/4000)⟩⟩, ⟨.polynomial 22, [8, 91, 76], ⟨24, true, (318787/1000000)⟩⟩, ⟨.polynomial 23, [5, 87, 73], ⟨25, true, (318019/1000000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (318019/1000000)⟩, ⟨24, true, (318787/1000000)⟩, ⟨256, true, (477/4000)⟩, ⟨267, true, (128681/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨37, true, (163323/1000000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨457, true, (95697/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 93, 67], ⟨34, true, (322553/1000000)⟩⟩, ⟨.polynomial 25, [93, 89, 8], ⟨45, true, (281697/1000000)⟩⟩, ⟨.polynomial 26, [94, 87, 15], ⟨49, true, (308091/1000000)⟩⟩, ⟨.polynomial 27, [7, 73, 63], ⟨239, true, (36823/100000)⟩⟩, ⟨.polynomial 28, [82, 6, 62], ⟨245, true, (1221/4000)⟩⟩, ⟨.polynomial 29, [83, 8, 58], ⟨247, true, (314681/1000000)⟩⟩, ⟨.polynomial 30, [84, 38, 25], ⟨269, false, (10193/15625)⟩⟩, ⟨.polynomial 31, [10, 77, 51], ⟨269, true, (314681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (314681/1000000)⟩, ⟨269, false, (10193/15625)⟩, ⟨247, true, (314681/1000000)⟩, ⟨245, true, (1221/4000)⟩, ⟨239, true, (36823/100000)⟩, ⟨49, true, (308091/1000000)⟩, ⟨45, true, (281697/1000000)⟩, ⟨34, true, (322553/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 17, 27], ⟨349, true, (367821/1000000)⟩⟩, ⟨.polynomial 33, [16, 64, 58], ⟨145, true, (281697/1000000)⟩⟩, ⟨.polynomial 34, [65, 23, 55], ⟨149, true, (308091/1000000)⟩⟩, ⟨.polynomial 35, [5, 53], ⟨47, true, (3201/31250)⟩⟩, ⟨.polynomial 36, [8, 5], ⟨236, true, (26683/200000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (718303/1000000)⟩⟩, ⟨.polynomial 38, [83], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [57, 93, 108, 25, 56, 53], ⟨56, false, (597/1000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (718303/1000000)⟩, ⟨236, true, (26683/200000)⟩, ⟨47, true, (3201/31250)⟩, ⟨149, true, (308091/1000000)⟩, ⟨145, true, (281697/1000000)⟩, ⟨349, true, (367821/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [58, 94, 109, 26, 38, 48], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [59, 95, 110, 27, 14, 92], ⟨469, true, (16883/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [59, 92, 106, 24, 60, 52], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [59, 86, 112, 30, 106, 31, 74], ⟨167, true, (49769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 80, 105, 25, 18, 89, 77], ⟨457, true, (134517/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [59, 0, 109, 9, 107, 10, 69], ⟨179, true, (12199/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [57, 82, 92, 26, 97, 13], ⟨479, true, (131143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 76, 26, 101, 96, 80, 69], ⟨569, true, (60987/500000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (60987/500000)⟩, ⟨479, true, (131143/1000000)⟩, ⟨179, true, (12199/100000)⟩, ⟨457, true, (134517/1000000)⟩, ⟨167, true, (49769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (16883/125000)⟩, ⟨269, false, (626307/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨569, true, (60987/500000)⟩, ⟨479, true, (131143/1000000)⟩, ⟨179, true, (12199/100000)⟩, ⟨167, true, (49769/500000)⟩, ⟨469, true, (16883/125000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (718303/1000000)⟩, ⟨236, true, (26683/200000)⟩, ⟨145, true, (281697/1000000)⟩, ⟨269, true, (314681/1000000)⟩, ⟨247, true, (314681/1000000)⟩, ⟨245, true, (1221/4000)⟩, ⟨239, true, (36823/100000)⟩, ⟨34, true, (322553/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨24, true, (318787/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨369, true, (71839/500000)⟩, ⟨137, true, (38003/250000)⟩, ⟨129, true, (55607/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨248, true, (55607/500000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 23, 24, 25, 28, 33, 36, 38, 40, 41, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 66, 67, 70, 72, 73, 74, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 102, 103, 106, 109, 110, 112, 113, 114, 117, 118, 119, 120, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 4, 11, 65, 76, 22, 69], ⟨16, true, (20083/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 2, 62, 13, 77, 23, 70], ⟨17, true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [31, 52, 56, 60, 79, 19, 18], ⟨26, true, (165839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 53, 57, 61, 21, 15, 66], ⟨267, true, (28647/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [33, 54, 58, 62, 18, 68, 66], ⟨269, true, (360471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [34, 55, 59, 63, 56, 6, 46], ⟨679, true, (49581/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [33, 8, 57, 26, 66, 16, 55], ⟨457, true, (151317/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [34, 9, 58, 27, 61, 51, 7], ⟨567, true, (31113/250000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (31113/250000)⟩, ⟨457, true, (151317/1000000)⟩, ⟨679, true, (49581/500000)⟩, ⟨269, true, (360471/1000000)⟩, ⟨267, true, (28647/200000)⟩, ⟨26, true, (165839/1000000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨16, true, (20083/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [34, 51, 55, 1, 25, 24, 84], ⟨27, true, (165839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 52, 56, 2, 24, 84, 83], ⟨37, true, (183639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 53, 57, 3, 83, 81, 9], ⟨67, true, (62501/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [36, 13, 12, 58, 36], ⟨479, false, (22537/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [36, 52, 16, 57, 69, 64, 63], ⟨367, true, (117433/1000000)⟩⟩, ⟨.polynomial 39, [27, 45], ⟨234, true, (118131/1000000)⟩⟩, ⟨.polynomial 40, [11, 87, 79], ⟨24, true, (351839/1000000)⟩⟩, ⟨.polynomial 41, [6, 85, 78], ⟨25, true, (351839/1000000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (351839/1000000)⟩, ⟨24, true, (351839/1000000)⟩, ⟨234, true, (118131/1000000)⟩, ⟨367, true, (117433/1000000)⟩, ⟨479, false, (22537/62500)⟩, ⟨67, true, (62501/500000)⟩, ⟨37, true, (183639/1000000)⟩, ⟨27, true, (165839/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [6, 84, 67], ⟨39, true, (369639/1000000)⟩⟩, ⟨.polynomial 43, [87, 6, 9], ⟨56, true, (171227/500000)⟩⟩, ⟨.polynomial 44, [83, 14, 64], ⟨247, true, (65847/200000)⟩⟩, ⟨.polynomial 45, [77, 6, 65], ⟨347, true, (303433/1000000)⟩⟩, ⟨.polynomial 46, [78, 39, 24], ⟨349, true, (185871/500000)⟩⟩, ⟨.polynomial 47, [14, 68, 64], ⟨145, true, (337317/1000000)⟩⟩, ⟨.polynomial 0, [69, 23, 24], ⟨149, true, (346133/1000000)⟩⟩, ⟨.polynomial 48, [68, 27, 63], ⟨489, true, (40133/125000)⟩⟩]
def state8 : List Endpoint := [⟨489, true, (40133/125000)⟩, ⟨149, true, (346133/1000000)⟩, ⟨145, true, (337317/1000000)⟩, ⟨349, true, (185871/500000)⟩, ⟨347, true, (303433/1000000)⟩, ⟨247, true, (65847/200000)⟩, ⟨56, true, (171227/500000)⟩, ⟨39, true, (369639/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [67, 16, 27], ⟨156, true, (31699/100000)⟩⟩, ⟨.polynomial 1, [10, 46, 101, 89, 58], ⟨29, true, (118279/1000000)⟩⟩, ⟨.polynomial 2, [12, 88, 40, 39, 58], ⟨235, true, (165843/1000000)⟩⟩, ⟨.polynomial 3, [94, 91, 41, 50, 57], ⟨234, true, (120359/1000000)⟩⟩, ⟨.polynomial 50, [95, 7, 42, 84, 63], ⟨389, true, (10427/100000)⟩⟩, ⟨.polynomial 6, [1, 5, 93, 85, 57], ⟨248, true, (122937/1000000)⟩⟩, ⟨.polynomial 7, [106, 7, 99, 96, 61], ⟨14, true, (62251/500000)⟩⟩, ⟨.polynomial 9, [5, 8, 100, 95, 67], ⟨129, true, (62837/500000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (62837/500000)⟩, ⟨14, true, (62251/500000)⟩, ⟨248, true, (122937/1000000)⟩, ⟨389, true, (10427/100000)⟩, ⟨234, true, (120359/1000000)⟩, ⟨235, true, (165843/1000000)⟩, ⟨29, true, (118279/1000000)⟩, ⟨156, true, (31699/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [46, 81, 94, 11, 64], ⟨359, true, (157401/1000000)⟩⟩, ⟨.polynomial 52, [99, 103, 80, 17, 14, 105, 70], ⟨127, true, (149001/1000000)⟩⟩, ⟨.polynomial 11, [93, 104, 81, 109, 14, 106, 71], ⟨137, true, (31061/200000)⟩⟩, ⟨.polynomial 12, [110, 100, 89, 20, 17, 7, 69], ⟨36, true, (164361/1000000)⟩⟩, ⟨.polynomial 14, [85, 45, 98, 94, 100, 90, 70], ⟨369, true, (1193/8000)⟩⟩, ⟨.polynomial 53, [6, 88, 84, 20, 35, 16, 64], ⟨47, true, (58943/500000)⟩⟩, ⟨.polynomial 54, [11, 86, 92, 104, 47, 16, 46], ⟨256, true, (69537/500000)⟩⟩, ⟨.polynomial 19, [90, 105, 100, 98, 53, 86, 64], ⟨237, true, (24581/125000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (24581/125000)⟩, ⟨256, true, (69537/500000)⟩, ⟨47, true, (58943/500000)⟩, ⟨369, true, (1193/8000)⟩, ⟨36, true, (164361/1000000)⟩, ⟨137, true, (31061/200000)⟩, ⟨127, true, (149001/1000000)⟩, ⟨359, true, (157401/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨237, true, (24581/125000)⟩, ⟨256, true, (69537/500000)⟩, ⟨47, true, (58943/500000)⟩, ⟨369, true, (1193/8000)⟩, ⟨36, true, (164361/1000000)⟩, ⟨137, true, (31061/200000)⟩, ⟨127, true, (149001/1000000)⟩, ⟨359, true, (157401/1000000)⟩, ⟨129, true, (62837/500000)⟩, ⟨14, true, (62251/500000)⟩, ⟨248, true, (122937/1000000)⟩, ⟨389, true, (10427/100000)⟩, ⟨234, true, (120359/1000000)⟩, ⟨29, true, (118279/1000000)⟩, ⟨156, true, (31699/100000)⟩, ⟨145, true, (337317/1000000)⟩, ⟨347, true, (303433/1000000)⟩, ⟨56, true, (171227/500000)⟩, ⟨39, true, (369639/1000000)⟩, ⟨25, true, (351839/1000000)⟩, ⟨24, true, (351839/1000000)⟩, ⟨479, false, (22537/62500)⟩, ⟨67, true, (62501/500000)⟩, ⟨37, true, (183639/1000000)⟩, ⟨457, true, (151317/1000000)⟩, ⟨679, true, (49581/500000)⟩, ⟨269, true, (360471/1000000)⟩, ⟨26, true, (165839/1000000)⟩, ⟨17, true, (95191/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨179, true, (12199/100000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨245, true, (1221/4000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 22, 23, 24, 25, 28, 29, 30, 33, 34, 35, 37, 38, 40, 42, 45, 46, 47, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [25, 72, 67, 56, 26, 55, 36], ⟨267, true, (146389/1000000)⟩⟩, ⟨.polynomial 55, [51, 66, 60, 16, 8, 56, 37], ⟨357, true, (14851/100000)⟩⟩, ⟨.polynomial 56, [14, 52, 68, 69, 36, 61, 23], ⟨235, true, (7269/40000)⟩⟩, ⟨.polynomial 57, [69, 33, 18, 62, 68, 53, 36], ⟨479, true, (145459/1000000)⟩⟩, ⟨.polynomial 24, [8, 82, 68], ⟨34, true, (350361/1000000)⟩⟩, ⟨.polynomial 26, [7, 79, 1], ⟨49, true, (71269/200000)⟩⟩, ⟨.polynomial 27, [6, 73, 65], ⟨239, true, (47831/125000)⟩⟩, ⟨.polynomial 28, [78, 8, 65], ⟨245, true, (162537/500000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (162537/500000)⟩, ⟨239, true, (47831/125000)⟩, ⟨49, true, (71269/200000)⟩, ⟨34, true, (350361/1000000)⟩, ⟨479, true, (145459/1000000)⟩, ⟨235, true, (7269/40000)⟩, ⟨357, true, (14851/100000)⟩, ⟨267, true, (146389/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [79, 7, 62], ⟨247, true, (332389/1000000)⟩⟩, ⟨.polynomial 34, [64, 5, 39], ⟨149, true, (360449/1000000)⟩⟩, ⟨.polynomial 58, [3, 48], ⟨123, true, (31139/250000)⟩⟩, ⟨.polynomial 36, [4, 42], ⟨236, true, (148381/1000000)⟩⟩, ⟨.polynomial 37, [27], ⟨134, false, (662683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [61, 84, 91, 40, 26, 56], ⟨269, false, (15607/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 85, 92, 41, 93, 3, 1], ⟨136, false, (113681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [63, 86, 93, 42, 9, 85], ⟨469, true, (2212/15625)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (2212/15625)⟩, ⟨136, false, (113681/250000)⟩, ⟨269, false, (15607/25000)⟩, ⟨134, false, (662683/1000000)⟩, ⟨236, true, (148381/1000000)⟩, ⟨123, true, (31139/250000)⟩, ⟨149, true, (360449/1000000)⟩, ⟨247, true, (332389/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [64, 87, 94, 43, 44, 22, 71], ⟨167, true, (100843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [64, 76, 91, 40, 34, 78, 46], ⟨567, true, (126979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 42, 94, 20, 93, 8, 69], ⟨179, true, (129047/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [51, 1, 41, 95, 65, 97], ⟨47, false, (210633/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 4, 46, 91, 100, 29, 95], ⟨16, true, (21191/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 5, 47, 92, 94, 84, 32], ⟨368, true, (18839/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 18, 89, 13, 102, 31, 97], ⟨17, true, (48171/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 19, 90, 14, 96, 86, 34], ⟨378, true, (97273/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (97273/1000000)⟩, ⟨17, true, (48171/500000)⟩, ⟨368, true, (18839/200000)⟩, ⟨16, true, (21191/200000)⟩, ⟨47, false, (210633/500000)⟩, ⟨179, true, (129047/1000000)⟩, ⟨567, true, (126979/1000000)⟩, ⟨167, true, (100843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [64, 82, 85, 88, 105, 44, 43], ⟨26, true, (44161/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 83, 86, 89, 25, 16, 94], ⟨267, true, (74213/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [66, 84, 87, 90, 19, 96, 94], ⟨269, true, (907/2500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [67, 85, 88, 91, 86, 23, 77], ⟨679, true, (25369/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [66, 9, 87, 33, 94, 43, 85], ⟨457, true, (40179/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [67, 10, 88, 34, 90, 43, 58], ⟨567, true, (129711/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [67, 82, 85, 1, 50, 49, 110], ⟨27, true, (44161/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 83, 86, 2, 109, 48, 10], ⟨67, true, (136923/1000000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (136923/1000000)⟩, ⟨27, true, (44161/250000)⟩, ⟨567, true, (129711/1000000)⟩, ⟨457, true, (40179/250000)⟩, ⟨679, true, (25369/250000)⟩, ⟨269, true, (907/2500)⟩, ⟨267, true, (74213/500000)⟩, ⟨26, true, (44161/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨67, true, (136923/1000000)⟩, ⟨27, true, (44161/250000)⟩, ⟨567, true, (129711/1000000)⟩, ⟨457, true, (40179/250000)⟩, ⟨679, true, (25369/250000)⟩, ⟨269, true, (907/2500)⟩, ⟨267, true, (74213/500000)⟩, ⟨26, true, (44161/250000)⟩, ⟨378, true, (97273/1000000)⟩, ⟨17, true, (48171/500000)⟩, ⟨368, true, (18839/200000)⟩, ⟨47, false, (210633/500000)⟩, ⟨179, true, (129047/1000000)⟩, ⟨167, true, (100843/1000000)⟩, ⟨469, true, (2212/15625)⟩, ⟨136, false, (113681/250000)⟩, ⟨269, false, (15607/25000)⟩, ⟨134, false, (662683/1000000)⟩, ⟨236, true, (148381/1000000)⟩, ⟨245, true, (162537/500000)⟩, ⟨239, true, (47831/125000)⟩, ⟨34, true, (350361/1000000)⟩, ⟨479, true, (145459/1000000)⟩, ⟨235, true, (7269/40000)⟩, ⟨357, true, (14851/100000)⟩, ⟨237, true, (24581/125000)⟩, ⟨47, true, (58943/500000)⟩, ⟨369, true, (1193/8000)⟩, ⟨137, true, (31061/200000)⟩, ⟨129, true, (62837/500000)⟩, ⟨248, true, (122937/1000000)⟩, ⟨347, true, (303433/1000000)⟩, ⟨39, true, (369639/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 24, 25, 27, 28, 29, 30, 32, 34, 35, 37, 40, 42, 48, 50, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [38, 52, 55, 3, 41, 17], ⟨347, false, (541537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [38, 13, 23, 56, 22, 79, 33], ⟨37, true, (195399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [39, 14, 24, 57, 39], ⟨479, false, (70707/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [39, 52, 17, 56, 34, 11, 61], ⟨367, true, (121497/1000000)⟩⟩, ⟨.polynomial 40, [11, 81, 74], ⟨24, true, (90661/250000)⟩⟩, ⟨.polynomial 41, [6, 80, 73], ⟨25, true, (90661/250000)⟩⟩, ⟨.polynomial 59, [4, 81, 30], ⟨35, true, (436909/1000000)⟩⟩, ⟨.polynomial 42, [5, 80, 65], ⟨39, true, (381399/1000000)⟩⟩]
def state15 : List Endpoint := [⟨39, true, (381399/1000000)⟩, ⟨35, true, (436909/1000000)⟩, ⟨25, true, (90661/250000)⟩, ⟨24, true, (90661/250000)⟩, ⟨367, true, (121497/1000000)⟩, ⟨479, false, (70707/200000)⟩, ⟨37, true, (195399/1000000)⟩, ⟨347, false, (541537/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 60, [34, 83, 11], ⟨45, true, (185801/500000)⟩⟩, ⟨.polynomial 43, [84, 9, 11], ⟨56, true, (179817/500000)⟩⟩, ⟨.polynomial 44, [80, 16, 64], ⟨247, true, (167213/500000)⟩⟩, ⟨.polynomial 45, [74, 7, 65], ⟨347, true, (307497/1000000)⟩⟩, ⟨.polynomial 46, [75, 39, 26], ⟨349, true, (383693/1000000)⟩⟩, ⟨.polynomial 61, [41, 71, 25], ⟨139, true, (47169/125000)⟩⟩, ⟨.polynomial 47, [17, 69, 66], ⟨145, true, (86679/250000)⟩⟩, ⟨.polynomial 0, [70, 37, 27], ⟨149, true, (183753/500000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (183753/500000)⟩, ⟨145, true, (86679/250000)⟩, ⟨139, true, (47169/125000)⟩, ⟨349, true, (383693/1000000)⟩, ⟨347, true, (307497/1000000)⟩, ⟨247, true, (167213/500000)⟩, ⟨56, true, (179817/500000)⟩, ⟨45, true, (185801/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [69, 30, 65], ⟨489, true, (20473/62500)⟩⟩, ⟨.polynomial 49, [69, 19, 30], ⟨156, true, (161777/500000)⟩⟩, ⟨.polynomial 1, [13, 47, 97, 87, 63], ⟨29, true, (125633/1000000)⟩⟩, ⟨.polynomial 3, [91, 88, 39, 49, 61], ⟨234, true, (63653/500000)⟩⟩, ⟨.polynomial 62, [81, 30, 80, 79, 35], ⟨358, true, (106937/1000000)⟩⟩, ⟨.polynomial 63, [80, 48, 7, 31, 36], ⟨389, true, (54333/500000)⟩⟩, ⟨.polynomial 64, [13, 92, 99, 41, 70], ⟨456, true, (93899/1000000)⟩⟩, ⟨.polynomial 6, [3, 6, 92, 85, 63], ⟨248, true, (126581/1000000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (126581/1000000)⟩, ⟨456, true, (93899/1000000)⟩, ⟨389, true, (54333/500000)⟩, ⟨358, true, (106937/1000000)⟩, ⟨234, true, (63653/500000)⟩, ⟨29, true, (125633/1000000)⟩, ⟨156, true, (161777/500000)⟩, ⟨489, true, (20473/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [103, 8, 98, 95, 67], ⟨14, true, (25591/200000)⟩⟩, ⟨.polynomial 51, [45, 82, 92, 12, 69], ⟨359, true, (32547/200000)⟩⟩, ⟨.polynomial 52, [97, 101, 81, 20, 15, 102, 73], ⟨127, true, (151157/1000000)⟩⟩, ⟨.polynomial 11, [91, 102, 82, 20, 15, 103, 74], ⟨137, true, (157537/1000000)⟩⟩, ⟨.polynomial 65, [79, 26, 14, 103, 2, 37, 63], ⟨79, true, (47811/500000)⟩⟩, ⟨.polynomial 66, [24, 89, 20, 47, 23, 92, 75], ⟨36, true, (177667/1000000)⟩⟩, ⟨.polynomial 14, [87, 48, 97, 93, 99, 90, 76], ⟨369, true, (75571/500000)⟩⟩, ⟨.polynomial 15, [50, 89, 88, 56, 98, 19, 75], ⟨357, true, (153237/1000000)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (153237/1000000)⟩, ⟨369, true, (75571/500000)⟩, ⟨36, true, (177667/1000000)⟩, ⟨79, true, (47811/500000)⟩, ⟨137, true, (157537/1000000)⟩, ⟨127, true, (151157/1000000)⟩, ⟨359, true, (32547/200000)⟩, ⟨14, true, (25591/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [7, 90, 87, 24, 41, 19, 71], ⟨47, true, (4889/40000)⟩⟩, ⟨.polynomial 54, [56, 89, 93, 104, 51, 18, 50], ⟨256, true, (81349/500000)⟩⟩, ⟨.polynomial 19, [92, 105, 100, 98, 54, 89, 71], ⟨237, true, (198977/1000000)⟩⟩, ⟨.polynomial 20, [39, 106, 101, 91, 40, 90, 72], ⟨267, true, (148471/1000000)⟩⟩, ⟨.polynomial 67, [115, 58, 110, 25, 17, 91, 47], ⟨129, true, (33419/250000)⟩⟩, ⟨.polynomial 57, [102, 49, 22, 95, 101, 87, 72], ⟨479, true, (149403/1000000)⟩⟩, ⟨.polynomial 24, [8, 115, 101], ⟨34, true, (363667/1000000)⟩⟩, ⟨.polynomial 68, [37, 10, 97], ⟨39, true, (384021/1000000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (384021/1000000)⟩, ⟨34, true, (363667/1000000)⟩, ⟨479, true, (149403/1000000)⟩, ⟨129, true, (33419/250000)⟩, ⟨267, true, (148471/1000000)⟩, ⟨237, true, (198977/1000000)⟩, ⟨256, true, (81349/500000)⟩, ⟨47, true, (4889/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨39, true, (384021/1000000)⟩, ⟨34, true, (363667/1000000)⟩, ⟨479, true, (149403/1000000)⟩, ⟨129, true, (33419/250000)⟩, ⟨267, true, (148471/1000000)⟩, ⟨237, true, (198977/1000000)⟩, ⟨256, true, (81349/500000)⟩, ⟨47, true, (4889/40000)⟩, ⟨357, true, (153237/1000000)⟩, ⟨369, true, (75571/500000)⟩, ⟨79, true, (47811/500000)⟩, ⟨137, true, (157537/1000000)⟩, ⟨127, true, (151157/1000000)⟩, ⟨14, true, (25591/200000)⟩, ⟨248, true, (126581/1000000)⟩, ⟨456, true, (93899/1000000)⟩, ⟨389, true, (54333/500000)⟩, ⟨358, true, (106937/1000000)⟩, ⟨234, true, (63653/500000)⟩, ⟨29, true, (125633/1000000)⟩, ⟨156, true, (161777/500000)⟩, ⟨145, true, (86679/250000)⟩, ⟨347, true, (307497/1000000)⟩, ⟨56, true, (179817/500000)⟩, ⟨25, true, (90661/250000)⟩, ⟨24, true, (90661/250000)⟩, ⟨479, false, (70707/200000)⟩, ⟨347, false, (541537/1000000)⟩, ⟨67, true, (136923/1000000)⟩, ⟨567, true, (129711/1000000)⟩, ⟨457, true, (40179/250000)⟩, ⟨269, true, (907/2500)⟩, ⟨26, true, (44161/250000)⟩, ⟨17, true, (48171/500000)⟩, ⟨179, true, (129047/1000000)⟩, ⟨269, false, (15607/25000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 30, 34, 35, 37, 39, 40, 42, 43, 45, 47, 49, 52, 56, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [7, 74, 30], ⟨45, true, (375941/1000000)⟩⟩, ⟨.polynomial 26, [8, 11, 3], ⟨49, true, (1469/4000)⟩⟩, ⟨.polynomial 27, [7, 68, 61], ⟨239, true, (384977/1000000)⟩⟩, ⟨.polynomial 28, [73, 9, 18], ⟨245, true, (349597/1000000)⟩⟩, ⟨.polynomial 29, [74, 8, 59], ⟨247, true, (334471/1000000)⟩⟩, ⟨.polynomial 69, [69, 66, 20], ⟨345, true, (279899/1000000)⟩⟩, ⟨.polynomial 70, [33, 65, 32], ⟨349, false, (100259/125000)⟩⟩, ⟨.polynomial 71, [18, 66, 41], ⟨139, true, (5931/15625)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (5931/15625)⟩, ⟨349, false, (100259/125000)⟩, ⟨345, true, (279899/1000000)⟩, ⟨247, true, (334471/1000000)⟩, ⟨245, true, (349597/1000000)⟩, ⟨239, true, (384977/1000000)⟩, ⟨49, true, (1469/4000)⟩, ⟨45, true, (375941/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [64, 10, 42], ⟨149, true, (7429/20000)⟩⟩, ⟨.polynomial 36, [6, 44], ⟨236, true, (75023/500000)⟩⟩, ⟨.polynomial 72, [28], ⟨123, true, (63653/500000)⟩⟩, ⟨.polynomial 37, [32], ⟨134, false, (163321/250000)⟩⟩, ⟨.polynomial 38, [6], ⟨135, false, (720101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 83, 89, 45, 32, 58], ⟨269, false, (623289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [63, 84, 90, 46, 91, 3, 2], ⟨136, false, (6992/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [64, 85, 91, 47, 14, 11], ⟨456, true, (97789/1000000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (97789/1000000)⟩, ⟨136, false, (6992/15625)⟩, ⟨269, false, (623289/1000000)⟩, ⟨135, false, (720101/1000000)⟩, ⟨134, false, (163321/250000)⟩, ⟨123, true, (63653/500000)⟩, ⟨236, true, (75023/500000)⟩, ⟨149, true, (7429/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 86, 92, 48, 14, 85], ⟨469, true, (71519/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 87, 93, 49, 50, 29, 73], ⟨167, true, (12661/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 48, 92, 25, 91, 9, 70], ⟨179, true, (13053/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [56, 48, 47, 93, 67, 95], ⟨47, false, (104527/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 4, 26, 90, 92, 83, 37], ⟨368, true, (47439/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [66, 4, 52, 91, 99, 34, 94], ⟨16, true, (26867/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 24, 88, 17, 100, 35, 95], ⟨17, true, (24177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 25, 89, 18, 95, 86, 39], ⟨378, true, (49489/500000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (49489/500000)⟩, ⟨17, true, (24177/250000)⟩, ⟨16, true, (26867/250000)⟩, ⟨368, true, (47439/500000)⟩, ⟨47, false, (104527/250000)⟩, ⟨179, true, (13053/100000)⟩, ⟨167, true, (12661/125000)⟩, ⟨469, true, (71519/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [66, 8, 85, 88, 103, 49, 48], ⟨26, true, (36027/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [67, 9, 86, 89, 30, 20, 93], ⟨267, true, (7501/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [68, 10, 87, 90, 23, 95, 93], ⟨269, true, (182029/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [68, 8, 86, 38, 21, 48, 85], ⟨457, true, (20319/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [69, 9, 87, 39, 89, 48, 64], ⟨567, true, (130689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [69, 82, 85, 1, 54, 53, 107], ⟨27, true, (36027/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [70, 83, 86, 2, 106, 53, 8], ⟨67, true, (140167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 84, 87, 3, 73, 19], ⟨347, false, (21407/40000)⟩⟩]
def state23 : List Endpoint := [⟨347, false, (21407/40000)⟩, ⟨67, true, (140167/1000000)⟩, ⟨27, true, (36027/200000)⟩, ⟨567, true, (130689/1000000)⟩, ⟨457, true, (20319/125000)⟩, ⟨269, true, (182029/500000)⟩, ⟨267, true, (7501/50000)⟩, ⟨26, true, (36027/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [71, 13, 34, 88, 33, 109, 32], ⟨37, true, (201403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [72, 14, 35, 89, 98, 25], ⟨137, true, (7879/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [73, 15, 36, 90, 73], ⟨479, false, (88013/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [73, 85, 18, 89, 57, 11, 94], ⟨367, true, (24477/200000)⟩⟩, ⟨.polynomial 40, [11, 112, 106], ⟨24, true, (73227/200000)⟩⟩, ⟨.polynomial 41, [7, 111, 105], ⟨25, true, (73227/200000)⟩⟩, ⟨.polynomial 59, [5, 112, 46], ⟨35, true, (11191/25000)⟩⟩, ⟨.polynomial 42, [6, 49, 98], ⟨39, true, (15601/40000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (15601/40000)⟩, ⟨35, true, (11191/25000)⟩, ⟨25, true, (73227/200000)⟩, ⟨24, true, (73227/200000)⟩, ⟨367, true, (24477/200000)⟩, ⟨479, false, (88013/250000)⟩, ⟨137, true, (7879/50000)⟩, ⟨37, true, (201403/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨39, true, (15601/40000)⟩, ⟨35, true, (11191/25000)⟩, ⟨25, true, (73227/200000)⟩, ⟨24, true, (73227/200000)⟩, ⟨367, true, (24477/200000)⟩, ⟨479, false, (88013/250000)⟩, ⟨137, true, (7879/50000)⟩, ⟨37, true, (201403/1000000)⟩, ⟨347, false, (21407/40000)⟩, ⟨67, true, (140167/1000000)⟩, ⟨567, true, (130689/1000000)⟩, ⟨457, true, (20319/125000)⟩, ⟨269, true, (182029/500000)⟩, ⟨267, true, (7501/50000)⟩, ⟨26, true, (36027/200000)⟩, ⟨17, true, (24177/250000)⟩, ⟨368, true, (47439/500000)⟩, ⟨47, false, (104527/250000)⟩, ⟨179, true, (13053/100000)⟩, ⟨167, true, (12661/125000)⟩, ⟨469, true, (71519/500000)⟩, ⟨456, true, (97789/1000000)⟩, ⟨136, false, (6992/15625)⟩, ⟨269, false, (623289/1000000)⟩, ⟨135, false, (720101/1000000)⟩, ⟨134, false, (163321/250000)⟩, ⟨236, true, (75023/500000)⟩, ⟨349, false, (100259/125000)⟩, ⟨239, true, (384977/1000000)⟩, ⟨479, true, (149403/1000000)⟩, ⟨129, true, (33419/250000)⟩, ⟨237, true, (198977/1000000)⟩, ⟨256, true, (81349/500000)⟩, ⟨47, true, (4889/40000)⟩, ⟨369, true, (75571/500000)⟩, ⟨248, true, (126581/1000000)⟩, ⟨234, true, (63653/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 37, 42, 43, 45, 46, 47, 49, 54, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [33, 75, 11], ⟨45, true, (377777/1000000)⟩⟩, ⟨.polynomial 43, [76, 10, 11], ⟨56, true, (22741/62500)⟩⟩, ⟨.polynomial 73, [73, 34, 23], ⟨245, true, (353487/1000000)⟩⟩, ⟨.polynomial 44, [74, 16, 59], ⟨247, true, (16801/50000)⟩⟩, ⟨.polynomial 74, [69, 66, 25], ⟨345, true, (283789/1000000)⟩⟩, ⟨.polynomial 45, [70, 9, 61], ⟨347, true, (61677/200000)⟩⟩, ⟨.polynomial 46, [71, 40, 26], ⟨349, true, (19359/50000)⟩⟩, ⟨.polynomial 61, [13, 67, 25], ⟨139, true, (38111/100000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (38111/100000)⟩, ⟨349, true, (19359/50000)⟩, ⟨347, true, (61677/200000)⟩, ⟨345, true, (283789/1000000)⟩, ⟨247, true, (16801/50000)⟩, ⟨245, true, (353487/1000000)⟩, ⟨56, true, (22741/62500)⟩, ⟨45, true, (377777/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [19, 65, 62], ⟨145, true, (43569/125000)⟩⟩, ⟨.polynomial 0, [66, 38, 27], ⟨149, true, (372933/1000000)⟩⟩, ⟨.polynomial 48, [65, 30, 61], ⟨489, true, (164519/500000)⟩⟩, ⟨.polynomial 49, [65, 21, 30], ⟨156, true, (324977/1000000)⟩⟩, ⟨.polynomial 1, [15, 42, 91, 82, 59], ⟨29, true, (32369/250000)⟩⟩, ⟨.polynomial 2, [49, 81, 41, 10, 59], ⟨235, true, (195783/1000000)⟩⟩, ⟨.polynomial 3, [87, 84, 42, 49, 58], ⟨234, true, (129233/1000000)⟩⟩, ⟨.polynomial 62, [78, 31, 77, 76, 37], ⟨358, true, (54657/500000)⟩⟩]
def state26 : List Endpoint := [⟨358, true, (54657/500000)⟩, ⟨234, true, (129233/1000000)⟩, ⟨235, true, (195783/1000000)⟩, ⟨29, true, (32369/250000)⟩, ⟨156, true, (324977/1000000)⟩, ⟨489, true, (164519/500000)⟩, ⟨149, true, (372933/1000000)⟩, ⟨145, true, (43569/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [77, 50, 8, 32, 38], ⟨389, true, (22443/200000)⟩⟩, ⟨.polynomial 64, [16, 88, 94, 14, 67], ⟨456, true, (98561/1000000)⟩⟩, ⟨.polynomial 6, [3, 7, 88, 82, 45], ⟨248, true, (33371/250000)⟩⟩, ⟨.polynomial 7, [98, 9, 93, 91, 64], ⟨14, true, (2013/15625)⟩⟩, ⟨.polynomial 51, [48, 79, 88, 13, 66], ⟨359, true, (41023/250000)⟩⟩, ⟨.polynomial 52, [93, 96, 78, 23, 17, 97, 70], ⟨127, true, (75921/500000)⟩⟩, ⟨.polynomial 11, [88, 97, 79, 23, 16, 98, 71], ⟨137, true, (159103/1000000)⟩⟩, ⟨.polynomial 65, [76, 30, 15, 98, 2, 38, 47], ⟨79, true, (97267/1000000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (97267/1000000)⟩, ⟨137, true, (159103/1000000)⟩, ⟨127, true, (75921/500000)⟩, ⟨359, true, (41023/250000)⟩, ⟨14, true, (2013/15625)⟩, ⟨248, true, (33371/250000)⟩, ⟨456, true, (98561/1000000)⟩, ⟨389, true, (22443/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 66, [27, 86, 23, 50, 26, 89, 72], ⟨36, true, (180847/1000000)⟩⟩, ⟨.polynomial 14, [84, 51, 93, 90, 95, 87, 73], ⟨369, true, (151367/1000000)⟩⟩, ⟨.polynomial 15, [23, 86, 85, 57, 94, 20, 72], ⟨357, true, (78391/500000)⟩⟩, ⟨.polynomial 53, [7, 87, 84, 27, 42, 20, 69], ⟨47, true, (62099/500000)⟩⟩, ⟨.polynomial 54, [14, 86, 90, 100, 54, 19, 53], ⟨256, true, (33669/200000)⟩⟩, ⟨.polynomial 19, [89, 101, 96, 95, 57, 86, 69], ⟨237, true, (99677/500000)⟩⟩, ⟨.polynomial 67, [109, 59, 104, 26, 17, 87, 47], ⟨129, true, (34193/250000)⟩⟩, ⟨.polynomial 56, [16, 83, 26, 98, 28, 91, 36], ⟨235, true, (40497/200000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (40497/200000)⟩, ⟨129, true, (34193/250000)⟩, ⟨237, true, (99677/500000)⟩, ⟨256, true, (33669/200000)⟩, ⟨47, true, (62099/500000)⟩, ⟨357, true, (78391/500000)⟩, ⟨369, true, (151367/1000000)⟩, ⟨36, true, (180847/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [27, 50, 23, 92, 98, 84, 56], ⟨479, true, (151269/1000000)⟩⟩, ⟨.polynomial 24, [8, 110, 98], ⟨34, true, (366847/1000000)⟩⟩, ⟨.polynomial 68, [41, 10, 94], ⟨39, true, (39167/100000)⟩⟩, ⟨.polynomial 25, [7, 110, 46], ⟨45, true, (1519/4000)⟩⟩, ⟨.polynomial 26, [8, 12, 3], ⟨49, true, (186367/500000)⟩⟩, ⟨.polynomial 27, [7, 104, 97], ⟨239, true, (192677/500000)⟩⟩, ⟨.polynomial 28, [109, 9, 20], ⟨245, true, (179953/500000)⟩⟩, ⟨.polynomial 69, [104, 101, 21], ⟨345, true, (284561/1000000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (284561/1000000)⟩, ⟨245, true, (179953/500000)⟩, ⟨239, true, (192677/500000)⟩, ⟨49, true, (186367/500000)⟩, ⟨45, true, (1519/4000)⟩, ⟨39, true, (39167/100000)⟩, ⟨34, true, (366847/1000000)⟩, ⟨479, true, (151269/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨345, true, (284561/1000000)⟩, ⟨245, true, (179953/500000)⟩, ⟨239, true, (192677/500000)⟩, ⟨49, true, (186367/500000)⟩, ⟨45, true, (1519/4000)⟩, ⟨39, true, (39167/100000)⟩, ⟨34, true, (366847/1000000)⟩, ⟨479, true, (151269/1000000)⟩, ⟨235, true, (40497/200000)⟩, ⟨129, true, (34193/250000)⟩, ⟨237, true, (99677/500000)⟩, ⟨256, true, (33669/200000)⟩, ⟨47, true, (62099/500000)⟩, ⟨357, true, (78391/500000)⟩, ⟨369, true, (151367/1000000)⟩, ⟨137, true, (159103/1000000)⟩, ⟨127, true, (75921/500000)⟩, ⟨14, true, (2013/15625)⟩, ⟨248, true, (33371/250000)⟩, ⟨389, true, (22443/200000)⟩, ⟨358, true, (54657/500000)⟩, ⟨234, true, (129233/1000000)⟩, ⟨29, true, (32369/250000)⟩, ⟨156, true, (324977/1000000)⟩, ⟨145, true, (43569/125000)⟩, ⟨347, true, (61677/200000)⟩, ⟨247, true, (16801/50000)⟩, ⟨56, true, (22741/62500)⟩, ⟨25, true, (73227/200000)⟩, ⟨24, true, (73227/200000)⟩, ⟨479, false, (88013/250000)⟩, ⟨347, false, (21407/40000)⟩, ⟨67, true, (140167/1000000)⟩, ⟨567, true, (130689/1000000)⟩, ⟨457, true, (20319/125000)⟩, ⟨269, true, (182029/500000)⟩, ⟨26, true, (36027/200000)⟩, ⟨17, true, (24177/250000)⟩, ⟨179, true, (13053/100000)⟩, ⟨269, false, (623289/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 23, 24, 25, 27, 28, 31, 34, 36, 38, 42, 43, 45, 48, 49, 50, 51, 52, 54, 55, 58, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 70, [31, 63, 30], ⟨349, false, (794227/1000000)⟩⟩, ⟨.polynomial 34, [61, 8, 39], ⟨149, true, (374799/1000000)⟩⟩, ⟨.polynomial 36, [4, 41], ⟨236, true, (150567/1000000)⟩⟩, ⟨.polynomial 72, [24], ⟨123, true, (129233/1000000)⟩⟩, ⟨.polynomial 37, [28], ⟨134, false, (81431/125000)⟩⟩, ⟨.polynomial 38, [5], ⟨135, false, (715439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [59, 80, 86, 42, 28, 55], ⟨269, false, (622771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [60, 81, 87, 43, 88, 3, 2], ⟨136, false, (6967/15625)⟩⟩]
def state30 : List Endpoint := [⟨136, false, (6967/15625)⟩, ⟨269, false, (622771/1000000)⟩, ⟨135, false, (715439/1000000)⟩, ⟨134, false, (81431/125000)⟩, ⟨123, true, (129233/1000000)⟩, ⟨236, true, (150567/1000000)⟩, ⟨149, true, (374799/1000000)⟩, ⟨349, false, (794227/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [61, 82, 88, 44, 12, 9], ⟨456, true, (24923/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 83, 89, 45, 12, 82], ⟨469, true, (143777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [63, 84, 90, 46, 47, 26, 70], ⟨167, true, (10143/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 45, 89, 23, 88, 9, 67], ⟨179, true, (130981/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [53, 45, 44, 90, 64, 92], ⟨47, false, (208489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 4, 24, 87, 89, 80, 33], ⟨368, true, (47599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 4, 49, 88, 96, 31, 91], ⟨16, true, (107883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 22, 85, 41, 97, 32, 92], ⟨17, true, (96801/1000000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (96801/1000000)⟩, ⟨16, true, (107883/1000000)⟩, ⟨368, true, (47599/500000)⟩, ⟨47, false, (208489/500000)⟩, ⟨179, true, (130981/1000000)⟩, ⟨167, true, (10143/100000)⟩, ⟨469, true, (143777/1000000)⟩, ⟨456, true, (24923/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 23, 86, 42, 92, 83, 35], ⟨378, true, (50183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [63, 8, 82, 85, 100, 46, 45], ⟨26, true, (181263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [64, 9, 83, 86, 28, 44, 90], ⟨267, true, (75343/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [65, 10, 84, 87, 21, 92, 90], ⟨269, true, (182237/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [65, 8, 83, 35, 20, 44, 82], ⟨457, true, (163807/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [66, 9, 84, 36, 86, 44, 61], ⟨567, true, (130947/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [66, 79, 82, 1, 51, 50, 104], ⟨27, true, (181263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 80, 83, 2, 103, 50, 8], ⟨67, true, (140999/1000000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (140999/1000000)⟩, ⟨27, true, (181263/1000000)⟩, ⟨567, true, (130947/1000000)⟩, ⟨457, true, (163807/1000000)⟩, ⟨269, true, (182237/500000)⟩, ⟨267, true, (75343/500000)⟩, ⟨26, true, (181263/1000000)⟩, ⟨378, true, (50183/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 81, 84, 3, 70, 19], ⟨347, false, (133483/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [68, 13, 32, 85, 31, 106, 30], ⟨37, true, (8143/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [69, 14, 33, 86, 69], ⟨479, false, (351601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [69, 81, 17, 85, 52, 10, 90], ⟨367, true, (122789/1000000)⟩⟩, ⟨.polynomial 40, [10, 108, 102], ⟨24, true, (367263/1000000)⟩⟩, ⟨.polynomial 41, [6, 107, 101], ⟨25, true, (367263/1000000)⟩⟩, ⟨.polynomial 59, [4, 108, 43], ⟨35, true, (453357/1000000)⟩⟩, ⟨.polynomial 60, [43, 109, 10], ⟨45, true, (76201/200000)⟩⟩]
def state33 : List Endpoint := [⟨45, true, (76201/200000)⟩, ⟨35, true, (453357/1000000)⟩, ⟨25, true, (367263/1000000)⟩, ⟨24, true, (367263/1000000)⟩, ⟨367, true, (122789/1000000)⟩, ⟨479, false, (351601/1000000)⟩, ⟨37, true, (8143/40000)⟩, ⟨347, false, (133483/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨45, true, (76201/200000)⟩, ⟨35, true, (453357/1000000)⟩, ⟨25, true, (367263/1000000)⟩, ⟨24, true, (367263/1000000)⟩, ⟨367, true, (122789/1000000)⟩, ⟨479, false, (351601/1000000)⟩, ⟨37, true, (8143/40000)⟩, ⟨347, false, (133483/250000)⟩, ⟨67, true, (140999/1000000)⟩, ⟨567, true, (130947/1000000)⟩, ⟨457, true, (163807/1000000)⟩, ⟨269, true, (182237/500000)⟩, ⟨267, true, (75343/500000)⟩, ⟨26, true, (181263/1000000)⟩, ⟨17, true, (96801/1000000)⟩, ⟨368, true, (47599/500000)⟩, ⟨47, false, (208489/500000)⟩, ⟨179, true, (130981/1000000)⟩, ⟨167, true, (10143/100000)⟩, ⟨469, true, (143777/1000000)⟩, ⟨456, true, (24923/250000)⟩, ⟨136, false, (6967/15625)⟩, ⟨269, false, (622771/1000000)⟩, ⟨135, false, (715439/1000000)⟩, ⟨134, false, (81431/125000)⟩, ⟨236, true, (150567/1000000)⟩, ⟨349, false, (794227/1000000)⟩, ⟨239, true, (192677/500000)⟩, ⟨479, true, (151269/1000000)⟩, ⟨235, true, (40497/200000)⟩, ⟨129, true, (34193/250000)⟩, ⟨237, true, (99677/500000)⟩, ⟨256, true, (33669/200000)⟩, ⟨357, true, (78391/500000)⟩, ⟨369, true, (151367/1000000)⟩, ⟨137, true, (159103/1000000)⟩, ⟨248, true, (33371/250000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 34, 39, 40, 41, 42, 43, 45, 46, 47, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [75, 8, 9], ⟨56, true, (182473/500000)⟩⟩, ⟨.polynomial 73, [72, 33, 21], ⟨245, true, (361037/1000000)⟩⟩, ⟨.polynomial 44, [73, 14, 58], ⟨247, true, (168343/500000)⟩⟩, ⟨.polynomial 74, [68, 65, 23], ⟨345, true, (71423/250000)⟩⟩, ⟨.polynomial 45, [69, 8, 60], ⟨347, true, (308789/1000000)⟩⟩, ⟨.polynomial 46, [70, 39, 24], ⟨349, true, (24259/62500)⟩⟩, ⟨.polynomial 61, [41, 66, 23], ⟨139, true, (95771/250000)⟩⟩, ⟨.polynomial 47, [17, 64, 61], ⟨145, true, (349807/1000000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (349807/1000000)⟩, ⟨139, true, (95771/250000)⟩, ⟨349, true, (24259/62500)⟩, ⟨347, true, (308789/1000000)⟩, ⟨345, true, (71423/250000)⟩, ⟨247, true, (168343/500000)⟩, ⟨245, true, (361037/1000000)⟩, ⟨56, true, (182473/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 0, [65, 36, 25], ⟨149, true, (1501/4000)⟩⟩, ⟨.polynomial 48, [64, 28, 60], ⟨489, true, (329777/1000000)⟩⟩, ⟨.polynomial 49, [64, 19, 28], ⟨156, true, (325377/1000000)⟩⟩, ⟨.polynomial 1, [14, 41, 90, 81, 58], ⟨29, true, (26189/200000)⟩⟩, ⟨.polynomial 3, [85, 82, 39, 48, 56], ⟨234, true, (132323/1000000)⟩⟩, ⟨.polynomial 62, [76, 28, 75, 74, 34], ⟨358, true, (110011/1000000)⟩⟩, ⟨.polynomial 63, [75, 48, 7, 29, 35], ⟨389, true, (1417/12500)⟩⟩, ⟨.polynomial 64, [15, 86, 92, 13, 65], ⟨456, true, (50007/500000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (50007/500000)⟩, ⟨389, true, (1417/12500)⟩, ⟨358, true, (110011/1000000)⟩, ⟨234, true, (132323/1000000)⟩, ⟨29, true, (26189/200000)⟩, ⟨156, true, (325377/1000000)⟩, ⟨489, true, (329777/1000000)⟩, ⟨149, true, (1501/4000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 6, [3, 6, 86, 80, 42], ⟨248, true, (68103/500000)⟩⟩, ⟨.polynomial 7, [96, 8, 91, 89, 62], ⟨14, true, (64603/500000)⟩⟩, ⟨.polynomial 51, [45, 77, 86, 12, 64], ⟨359, true, (164439/1000000)⟩⟩, ⟨.polynomial 52, [91, 94, 76, 21, 16, 95, 68], ⟨127, true, (38021/250000)⟩⟩, ⟨.polynomial 11, [86, 95, 77, 21, 15, 96, 69], ⟨137, true, (19991/125000)⟩⟩, ⟨.polynomial 65, [74, 27, 14, 96, 2, 35, 44], ⟨79, true, (24627/250000)⟩⟩, ⟨.polynomial 75, [4, 55, 79, 23, 36, 18, 45], ⟨47, true, (125901/1000000)⟩⟩, ⟨.polynomial 66, [26, 85, 23, 48, 25, 88, 71], ⟨36, true, (182141/1000000)⟩⟩]
def state36 : List Endpoint := [⟨36, true, (182141/1000000)⟩, ⟨47, true, (125901/1000000)⟩, ⟨79, true, (24627/250000)⟩, ⟨137, true, (19991/125000)⟩, ⟨127, true, (38021/250000)⟩, ⟨359, true, (164439/1000000)⟩, ⟨14, true, (64603/500000)⟩, ⟨248, true, (68103/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [83, 49, 92, 89, 94, 86, 72], ⟨369, true, (151437/1000000)⟩⟩, ⟨.polynomial 15, [23, 85, 84, 56, 93, 20, 71], ⟨357, true, (157751/1000000)⟩⟩, ⟨.polynomial 54, [55, 84, 88, 98, 51, 18, 50], ⟨256, true, (34069/200000)⟩⟩, ⟨.polynomial 19, [87, 99, 94, 93, 54, 84, 67], ⟨237, true, (39883/200000)⟩⟩, ⟨.polynomial 67, [107, 56, 102, 25, 16, 85, 44], ⟨129, true, (27607/200000)⟩⟩, ⟨.polynomial 56, [16, 81, 25, 96, 27, 89, 34], ⟨235, true, (103031/500000)⟩⟩, ⟨.polynomial 57, [26, 47, 22, 90, 96, 82, 53], ⟨479, true, (30589/200000)⟩⟩, ⟨.polynomial 24, [7, 108, 96], ⟨34, true, (368141/1000000)⟩⟩]
def state37 : List Endpoint := [⟨34, true, (368141/1000000)⟩, ⟨479, true, (30589/200000)⟩, ⟨235, true, (103031/500000)⟩, ⟨129, true, (27607/200000)⟩, ⟨237, true, (39883/200000)⟩, ⟨256, true, (34069/200000)⟩, ⟨357, true, (157751/1000000)⟩, ⟨369, true, (151437/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨34, true, (368141/1000000)⟩, ⟨479, true, (30589/200000)⟩, ⟨235, true, (103031/500000)⟩, ⟨129, true, (27607/200000)⟩, ⟨237, true, (39883/200000)⟩, ⟨256, true, (34069/200000)⟩, ⟨357, true, (157751/1000000)⟩, ⟨369, true, (151437/1000000)⟩, ⟨47, true, (125901/1000000)⟩, ⟨79, true, (24627/250000)⟩, ⟨137, true, (19991/125000)⟩, ⟨127, true, (38021/250000)⟩, ⟨14, true, (64603/500000)⟩, ⟨248, true, (68103/500000)⟩, ⟨456, true, (50007/500000)⟩, ⟨389, true, (1417/12500)⟩, ⟨358, true, (110011/1000000)⟩, ⟨234, true, (132323/1000000)⟩, ⟨29, true, (26189/200000)⟩, ⟨156, true, (325377/1000000)⟩, ⟨145, true, (349807/1000000)⟩, ⟨347, true, (308789/1000000)⟩, ⟨247, true, (168343/500000)⟩, ⟨56, true, (182473/500000)⟩, ⟨25, true, (367263/1000000)⟩, ⟨24, true, (367263/1000000)⟩, ⟨479, false, (351601/1000000)⟩, ⟨37, true, (8143/40000)⟩, ⟨347, false, (133483/250000)⟩, ⟨67, true, (140999/1000000)⟩, ⟨567, true, (130947/1000000)⟩, ⟨457, true, (163807/1000000)⟩, ⟨269, true, (182237/500000)⟩, ⟨26, true, (181263/1000000)⟩, ⟨17, true, (96801/1000000)⟩, ⟨179, true, (130981/1000000)⟩, ⟨269, false, (622771/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 29, 31, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 49, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 68, [27, 9, 60], ⟨39, true, (395083/1000000)⟩⟩, ⟨.polynomial 25, [9, 76, 32], ⟨45, true, (95677/250000)⟩⟩, ⟨.polynomial 26, [10, 11, 3], ⟨49, true, (188677/500000)⟩⟩, ⟨.polynomial 27, [7, 70, 63], ⟨239, true, (77083/200000)⟩⟩, ⟨.polynomial 28, [75, 9, 18], ⟨245, true, (363359/1000000)⟩⟩, ⟨.polynomial 69, [70, 67, 19], ⟨345, true, (143007/500000)⟩⟩, ⟨.polynomial 70, [34, 66, 32], ⟨349, false, (792533/1000000)⟩⟩, ⟨.polynomial 34, [64, 8, 42], ⟨149, true, (188463/500000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (188463/500000)⟩, ⟨349, false, (792533/1000000)⟩, ⟨345, true, (143007/500000)⟩, ⟨245, true, (363359/1000000)⟩, ⟨239, true, (77083/200000)⟩, ⟨49, true, (188677/500000)⟩, ⟨45, true, (95677/250000)⟩, ⟨39, true, (395083/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [4, 44], ⟨236, true, (75393/500000)⟩⟩, ⟨.polynomial 72, [26], ⟨123, true, (132323/1000000)⟩⟩, ⟨.polynomial 37, [30], ⟨134, false, (650193/1000000)⟩⟩, ⟨.polynomial 38, [5], ⟨135, false, (356993/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 83, 89, 45, 30, 58], ⟨269, false, (622573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [63, 84, 90, 46, 91, 3, 2], ⟨136, false, (222277/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [64, 85, 91, 47, 12, 9], ⟨456, true, (25139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 86, 92, 48, 12, 85], ⟨469, true, (144399/1000000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (144399/1000000)⟩, ⟨456, true, (25139/250000)⟩, ⟨136, false, (222277/500000)⟩, ⟨269, false, (622573/1000000)⟩, ⟨135, false, (356993/500000)⟩, ⟨134, false, (650193/1000000)⟩, ⟨123, true, (132323/1000000)⟩, ⟨236, true, (75393/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 87, 93, 49, 50, 27, 73], ⟨167, true, (4059/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 48, 92, 25, 91, 9, 70], ⟨179, true, (32817/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [56, 48, 47, 93, 67, 95], ⟨47, false, (10417/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 4, 24, 90, 92, 83, 35], ⟨368, true, (23823/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [66, 4, 52, 91, 99, 32, 94], ⟨16, true, (21611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 22, 88, 43, 100, 33, 95], ⟨17, true, (96841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 23, 89, 44, 95, 86, 37], ⟨378, true, (5041/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [66, 8, 85, 88, 103, 48, 47], ⟨26, true, (45407/250000)⟩⟩]
def state40 : List Endpoint := [⟨26, true, (45407/250000)⟩, ⟨378, true, (5041/50000)⟩, ⟨17, true, (96841/1000000)⟩, ⟨16, true, (21611/200000)⟩, ⟨368, true, (23823/250000)⟩, ⟨47, false, (10417/25000)⟩, ⟨179, true, (32817/250000)⟩, ⟨167, true, (4059/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [67, 9, 86, 89, 28, 46, 93], ⟨267, true, (37741/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [68, 10, 87, 90, 21, 95, 93], ⟨269, true, (91161/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [68, 8, 86, 36, 20, 46, 85], ⟨457, true, (41083/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [69, 9, 87, 37, 89, 46, 64], ⟨567, true, (26207/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [69, 82, 85, 1, 53, 52, 107], ⟨27, true, (45407/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [70, 83, 86, 2, 106, 52, 8], ⟨67, true, (70619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 84, 87, 3, 73, 19], ⟨347, false, (533083/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [71, 13, 32, 88, 31, 109, 30], ⟨37, true, (102279/500000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (102279/500000)⟩, ⟨347, false, (533083/1000000)⟩, ⟨67, true, (70619/500000)⟩, ⟨27, true, (45407/250000)⟩, ⟨567, true, (26207/200000)⟩, ⟨457, true, (41083/250000)⟩, ⟨269, true, (91161/250000)⟩, ⟨267, true, (37741/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨37, true, (102279/500000)⟩, ⟨347, false, (533083/1000000)⟩, ⟨67, true, (70619/500000)⟩, ⟨27, true, (45407/250000)⟩, ⟨567, true, (26207/200000)⟩, ⟨457, true, (41083/250000)⟩, ⟨269, true, (91161/250000)⟩, ⟨267, true, (37741/250000)⟩, ⟨26, true, (45407/250000)⟩, ⟨378, true, (5041/50000)⟩, ⟨17, true, (96841/1000000)⟩, ⟨368, true, (23823/250000)⟩, ⟨47, false, (10417/25000)⟩, ⟨179, true, (32817/250000)⟩, ⟨167, true, (4059/40000)⟩, ⟨469, true, (144399/1000000)⟩, ⟨456, true, (25139/250000)⟩, ⟨136, false, (222277/500000)⟩, ⟨269, false, (622573/1000000)⟩, ⟨135, false, (356993/500000)⟩, ⟨134, false, (650193/1000000)⟩, ⟨236, true, (75393/500000)⟩, ⟨349, false, (792533/1000000)⟩, ⟨239, true, (77083/200000)⟩, ⟨479, true, (30589/200000)⟩, ⟨235, true, (103031/500000)⟩, ⟨129, true, (27607/200000)⟩, ⟨237, true, (39883/200000)⟩, ⟨256, true, (34069/200000)⟩, ⟨357, true, (157751/1000000)⟩, ⟨369, true, (151437/1000000)⟩, ⟨47, true, (125901/1000000)⟩, ⟨137, true, (19991/125000)⟩, ⟨248, true, (68103/500000)⟩, ⟨347, true, (308789/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [38, 13, 24, 55, 38], ⟨479, false, (175657/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [38, 50, 16, 54, 35, 10, 59], ⟨367, true, (122941/1000000)⟩⟩, ⟨.polynomial 40, [10, 77, 71], ⟨24, true, (91907/250000)⟩⟩, ⟨.polynomial 41, [6, 76, 70], ⟨25, true, (91907/250000)⟩⟩, ⟨.polynomial 59, [4, 77, 33], ⟨35, true, (455309/1000000)⟩⟩, ⟨.polynomial 60, [36, 78, 10], ⟨45, true, (383233/1000000)⟩⟩, ⟨.polynomial 43, [79, 8, 10], ⟨56, true, (365273/1000000)⟩⟩, ⟨.polynomial 73, [76, 35, 23], ⟨245, true, (363901/1000000)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (363901/1000000)⟩, ⟨56, true, (365273/1000000)⟩, ⟨45, true, (383233/1000000)⟩, ⟨35, true, (455309/1000000)⟩, ⟨25, true, (91907/250000)⟩, ⟨24, true, (91907/250000)⟩, ⟨367, true, (122941/1000000)⟩, ⟨479, false, (175657/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [77, 15, 62], ⟨247, true, (84241/250000)⟩⟩, ⟨.polynomial 74, [72, 69, 25], ⟨345, true, (71639/250000)⟩⟩, ⟨.polynomial 45, [73, 8, 64], ⟨347, true, (308941/1000000)⟩⟩, ⟨.polynomial 46, [74, 41, 26], ⟨349, true, (97209/250000)⟩⟩, ⟨.polynomial 61, [44, 70, 25], ⟨139, true, (96049/250000)⟩⟩, ⟨.polynomial 47, [18, 68, 65], ⟨145, true, (87583/250000)⟩⟩, ⟨.polynomial 0, [69, 38, 27], ⟨149, true, (377213/1000000)⟩⟩, ⟨.polynomial 48, [68, 30, 64], ⟨489, true, (330399/1000000)⟩⟩]
def state43 : List Endpoint := [⟨489, true, (330399/1000000)⟩, ⟨149, true, (377213/1000000)⟩, ⟨145, true, (87583/250000)⟩, ⟨139, true, (96049/250000)⟩, ⟨349, true, (97209/250000)⟩, ⟨347, true, (308941/1000000)⟩, ⟨345, true, (71639/250000)⟩, ⟨247, true, (84241/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 49, [68, 20, 30], ⟨156, true, (32551/100000)⟩⟩, ⟨.polynomial 1, [14, 43, 94, 85, 62], ⟨29, true, (32883/250000)⟩⟩, ⟨.polynomial 3, [89, 86, 41, 51, 60], ⟨234, true, (133529/1000000)⟩⟩, ⟨.polynomial 62, [80, 30, 79, 78, 36], ⟨358, true, (110431/1000000)⟩⟩, ⟨.polynomial 63, [79, 50, 7, 31, 37], ⟨389, true, (57017/500000)⟩⟩, ⟨.polynomial 64, [15, 90, 96, 13, 69], ⟨456, true, (1007/10000)⟩⟩, ⟨.polynomial 6, [3, 6, 90, 84, 44], ⟨248, true, (8569/62500)⟩⟩, ⟨.polynomial 7, [100, 8, 95, 93, 66], ⟨14, true, (32381/250000)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (32381/250000)⟩, ⟨248, true, (8569/62500)⟩, ⟨456, true, (1007/10000)⟩, ⟨389, true, (57017/500000)⟩, ⟨358, true, (110431/1000000)⟩, ⟨234, true, (133529/1000000)⟩, ⟨29, true, (32883/250000)⟩, ⟨156, true, (32551/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [47, 81, 90, 12, 68], ⟨359, true, (82333/500000)⟩⟩, ⟨.polynomial 11, [89, 98, 80, 20, 14, 99, 72], ⟨137, true, (160211/1000000)⟩⟩, ⟨.polynomial 65, [77, 26, 13, 99, 1, 36, 45], ⟨79, true, (49511/500000)⟩⟩, ⟨.polynomial 75, [3, 56, 82, 22, 37, 17, 46], ⟨47, true, (12679/100000)⟩⟩, ⟨.polynomial 66, [25, 88, 22, 49, 24, 91, 74], ⟨36, true, (182847/1000000)⟩⟩, ⟨.polynomial 14, [86, 50, 95, 92, 97, 89, 75], ⟨369, true, (75733/500000)⟩⟩, ⟨.polynomial 15, [22, 88, 87, 57, 96, 19, 74], ⟨357, true, (15811/100000)⟩⟩, ⟨.polynomial 54, [56, 87, 91, 101, 52, 17, 51], ⟨256, true, (6857/40000)⟩⟩]
def state45 : List Endpoint := [⟨256, true, (6857/40000)⟩, ⟨357, true, (15811/100000)⟩, ⟨369, true, (75733/500000)⟩, ⟨36, true, (182847/1000000)⟩, ⟨47, true, (12679/100000)⟩, ⟨79, true, (49511/500000)⟩, ⟨137, true, (160211/1000000)⟩, ⟨359, true, (82333/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 19, [90, 102, 97, 96, 55, 87, 70], ⟨237, true, (3116/15625)⟩⟩, ⟨.polynomial 67, [110, 57, 105, 24, 15, 88, 45], ⟨129, true, (138701/1000000)⟩⟩, ⟨.polynomial 56, [15, 84, 24, 99, 26, 92, 33], ⟨235, true, (207537/1000000)⟩⟩, ⟨.polynomial 57, [25, 48, 21, 93, 99, 85, 54], ⟨479, true, (76799/500000)⟩⟩, ⟨.polynomial 24, [7, 111, 99], ⟨34, true, (368847/1000000)⟩⟩, ⟨.polynomial 68, [37, 10, 95], ⟨39, true, (19829/50000)⟩⟩, ⟨.polynomial 25, [10, 111, 43], ⟨45, true, (192061/500000)⟩⟩, ⟨.polynomial 26, [11, 12, 3], ⟨49, true, (37941/100000)⟩⟩]
def state46 : List Endpoint := [⟨49, true, (37941/100000)⟩, ⟨45, true, (192061/500000)⟩, ⟨39, true, (19829/50000)⟩, ⟨34, true, (368847/1000000)⟩, ⟨479, true, (76799/500000)⟩, ⟨235, true, (207537/1000000)⟩, ⟨129, true, (138701/1000000)⟩, ⟨237, true, (3116/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨49, true, (37941/100000)⟩, ⟨45, true, (192061/500000)⟩, ⟨39, true, (19829/50000)⟩, ⟨34, true, (368847/1000000)⟩, ⟨479, true, (76799/500000)⟩, ⟨235, true, (207537/1000000)⟩, ⟨129, true, (138701/1000000)⟩, ⟨237, true, (3116/15625)⟩, ⟨256, true, (6857/40000)⟩, ⟨357, true, (15811/100000)⟩, ⟨369, true, (75733/500000)⟩, ⟨47, true, (12679/100000)⟩, ⟨137, true, (160211/1000000)⟩, ⟨14, true, (32381/250000)⟩, ⟨248, true, (8569/62500)⟩, ⟨456, true, (1007/10000)⟩, ⟨389, true, (57017/500000)⟩, ⟨358, true, (110431/1000000)⟩, ⟨234, true, (133529/1000000)⟩, ⟨29, true, (32883/250000)⟩, ⟨156, true, (32551/100000)⟩, ⟨145, true, (87583/250000)⟩, ⟨347, true, (308941/1000000)⟩, ⟨247, true, (84241/250000)⟩, ⟨56, true, (365273/1000000)⟩, ⟨25, true, (91907/250000)⟩, ⟨24, true, (91907/250000)⟩, ⟨479, false, (175657/500000)⟩, ⟨347, false, (533083/1000000)⟩, ⟨67, true, (70619/500000)⟩, ⟨567, true, (26207/200000)⟩, ⟨457, true, (41083/250000)⟩, ⟨269, true, (91161/250000)⟩, ⟨26, true, (45407/250000)⟩, ⟨179, true, (32817/250000)⟩, ⟨269, false, (622573/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 29, 31, 33, 36, 37, 39, 41, 42, 44, 45, 46, 48, 53, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 27, [7, 66, 59], ⟨239, true, (24089/62500)⟩⟩, ⟨.polynomial 28, [71, 9, 16], ⟨245, true, (2921/8000)⟩⟩, ⟨.polynomial 69, [66, 63, 17], ⟨345, true, (2867/10000)⟩⟩, ⟨.polynomial 70, [31, 62, 30], ⟨349, false, (791397/1000000)⟩⟩, ⟨.polynomial 34, [60, 8, 38], ⟨149, true, (188933/500000)⟩⟩, ⟨.polynomial 36, [4, 40], ⟨236, true, (9429/62500)⟩⟩, ⟨.polynomial 72, [24], ⟨123, true, (133529/1000000)⟩⟩, ⟨.polynomial 37, [28], ⟨134, false, (162417/250000)⟩⟩]
def state47 : List Endpoint := [⟨134, false, (162417/250000)⟩, ⟨123, true, (133529/1000000)⟩, ⟨236, true, (9429/62500)⟩, ⟨149, true, (188933/500000)⟩, ⟨349, false, (791397/1000000)⟩, ⟨345, true, (2867/10000)⟩, ⟨245, true, (2921/8000)⟩, ⟨239, true, (24089/62500)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [5], ⟨135, false, (7133/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [58, 79, 85, 42, 28, 54], ⟨269, false, (311247/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [59, 80, 86, 43, 87, 3, 2], ⟨136, false, (55501/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [60, 81, 87, 44, 12, 9], ⟨456, true, (20197/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [61, 82, 88, 45, 12, 81], ⟨469, true, (144677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 44, 87, 24, 86, 8, 65], ⟨179, true, (65697/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [51, 44, 43, 88, 62, 90], ⟨47, false, (208289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 3, 23, 85, 87, 78, 32], ⟨368, true, (95349/1000000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (95349/1000000)⟩, ⟨47, false, (208289/500000)⟩, ⟨179, true, (65697/500000)⟩, ⟨469, true, (144677/1000000)⟩, ⟨456, true, (20197/200000)⟩, ⟨136, false, (55501/125000)⟩, ⟨269, false, (311247/500000)⟩, ⟨135, false, (7133/10000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 3, 48, 86, 94, 29, 89], ⟨16, true, (54097/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 21, 83, 40, 95, 30, 90], ⟨17, true, (31/320)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 22, 84, 41, 90, 81, 34], ⟨378, true, (50543/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [61, 7, 80, 83, 98, 45, 44], ⟨26, true, (90873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [62, 8, 81, 84, 27, 43, 88], ⟨267, true, (15109/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [62, 7, 80, 33, 18, 42, 79], ⟨457, true, (164569/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [63, 8, 81, 34, 83, 42, 58], ⟨567, true, (26213/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 76, 79, 1, 49, 48, 101], ⟨27, true, (90873/500000)⟩⟩]
def state49 : List Endpoint := [⟨27, true, (90873/500000)⟩, ⟨567, true, (26213/200000)⟩, ⟨457, true, (164569/1000000)⟩, ⟨267, true, (15109/100000)⟩, ⟨26, true, (90873/500000)⟩, ⟨378, true, (50543/500000)⟩, ⟨17, true, (31/320)⟩, ⟨16, true, (54097/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 77, 80, 2, 100, 48, 7], ⟨67, true, (17667/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 78, 81, 3, 67, 17], ⟨347, false, (532727/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [65, 12, 30, 82, 29, 103, 28], ⟨37, true, (205021/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [66, 13, 31, 83, 66], ⟨479, false, (87797/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [66, 78, 15, 82, 50, 9, 87], ⟨367, true, (123019/1000000)⟩⟩, ⟨.polynomial 40, [9, 105, 99], ⟨24, true, (183873/500000)⟩⟩, ⟨.polynomial 41, [6, 104, 98], ⟨25, true, (183873/500000)⟩⟩, ⟨.polynomial 59, [4, 105, 40], ⟨35, true, (456131/1000000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (456131/1000000)⟩, ⟨25, true, (183873/500000)⟩, ⟨24, true, (183873/500000)⟩, ⟨367, true, (123019/1000000)⟩, ⟨479, false, (87797/250000)⟩, ⟨37, true, (205021/1000000)⟩, ⟨347, false, (532727/1000000)⟩, ⟨67, true, (17667/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨35, true, (456131/1000000)⟩, ⟨25, true, (183873/500000)⟩, ⟨24, true, (183873/500000)⟩, ⟨367, true, (123019/1000000)⟩, ⟨479, false, (87797/250000)⟩, ⟨37, true, (205021/1000000)⟩, ⟨347, false, (532727/1000000)⟩, ⟨67, true, (17667/125000)⟩, ⟨567, true, (26213/200000)⟩, ⟨457, true, (164569/1000000)⟩, ⟨267, true, (15109/100000)⟩, ⟨26, true, (90873/500000)⟩, ⟨17, true, (31/320)⟩, ⟨368, true, (95349/1000000)⟩, ⟨47, false, (208289/500000)⟩, ⟨179, true, (65697/500000)⟩, ⟨469, true, (144677/1000000)⟩, ⟨456, true, (20197/200000)⟩, ⟨136, false, (55501/125000)⟩, ⟨269, false, (311247/500000)⟩, ⟨135, false, (7133/10000)⟩, ⟨134, false, (162417/250000)⟩, ⟨236, true, (9429/62500)⟩, ⟨349, false, (791397/1000000)⟩, ⟨239, true, (24089/62500)⟩, ⟨479, true, (76799/500000)⟩, ⟨235, true, (207537/1000000)⟩, ⟨129, true, (138701/1000000)⟩, ⟨237, true, (3116/15625)⟩, ⟨256, true, (6857/40000)⟩, ⟨357, true, (15811/100000)⟩, ⟨369, true, (75733/500000)⟩, ⟨47, true, (12679/100000)⟩, ⟨137, true, (160211/1000000)⟩, ⟨248, true, (8569/62500)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [32, 72, 9], ⟨45, true, (384359/1000000)⟩⟩, ⟨.polynomial 73, [69, 30, 18], ⟨245, true, (36541/100000)⟩⟩, ⟨.polynomial 44, [70, 12, 55], ⟨247, true, (33709/100000)⟩⟩, ⟨.polynomial 74, [65, 62, 20], ⟨345, true, (57397/200000)⟩⟩, ⟨.polynomial 45, [66, 7, 57], ⟨347, true, (309019/1000000)⟩⟩, ⟨.polynomial 46, [67, 36, 21], ⟨349, true, (389143/1000000)⟩⟩, ⟨.polynomial 61, [39, 63, 21], ⟨139, true, (76921/200000)⟩⟩, ⟨.polynomial 47, [16, 61, 58], ⟨145, true, (350569/1000000)⟩⟩]
def state51 : List Endpoint := [⟨145, true, (350569/1000000)⟩, ⟨139, true, (76921/200000)⟩, ⟨349, true, (389143/1000000)⟩, ⟨347, true, (309019/1000000)⟩, ⟨345, true, (57397/200000)⟩, ⟨247, true, (33709/100000)⟩, ⟨245, true, (36541/100000)⟩, ⟨45, true, (384359/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 0, [62, 33, 23], ⟨149, true, (47249/125000)⟩⟩, ⟨.polynomial 48, [61, 25, 57], ⟨489, true, (330677/1000000)⟩⟩, ⟨.polynomial 1, [12, 37, 86, 77, 54], ⟨29, true, (13183/100000)⟩⟩, ⟨.polynomial 3, [81, 78, 35, 45, 52], ⟨234, true, (5357/40000)⟩⟩, ⟨.polynomial 62, [72, 25, 71, 70, 30], ⟨358, true, (110621/1000000)⟩⟩, ⟨.polynomial 63, [71, 44, 6, 26, 31], ⟨389, true, (114317/1000000)⟩⟩, ⟨.polynomial 64, [13, 82, 88, 12, 61], ⟨456, true, (20211/200000)⟩⟩, ⟨.polynomial 6, [3, 5, 82, 76, 38], ⟨248, true, (137513/1000000)⟩⟩]
def state52 : List Endpoint := [⟨248, true, (137513/1000000)⟩, ⟨456, true, (20211/200000)⟩, ⟨389, true, (114317/1000000)⟩, ⟨358, true, (110621/1000000)⟩, ⟨234, true, (5357/40000)⟩, ⟨29, true, (13183/100000)⟩, ⟨489, true, (330677/1000000)⟩, ⟨149, true, (47249/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 7, [92, 7, 87, 85, 58], ⟨14, true, (129649/1000000)⟩⟩, ⟨.polynomial 51, [41, 73, 82, 11, 60], ⟨359, true, (41191/250000)⟩⟩, ⟨.polynomial 11, [81, 90, 72, 18, 13, 91, 64], ⟨137, true, (160333/1000000)⟩⟩, ⟨.polynomial 65, [69, 24, 12, 91, 1, 31, 39], ⟨79, true, (24813/250000)⟩⟩, ⟨.polynomial 75, [3, 50, 74, 20, 32, 16, 40], ⟨47, true, (7949/62500)⟩⟩, ⟨.polynomial 66, [23, 80, 20, 43, 22, 83, 66], ⟨36, true, (183169/1000000)⟩⟩, ⟨.polynomial 14, [78, 44, 87, 84, 89, 81, 67], ⟨369, true, (151477/1000000)⟩⟩, ⟨.polynomial 15, [21, 80, 79, 51, 88, 18, 66], ⟨357, true, (19787/125000)⟩⟩]
def state53 : List Endpoint := [⟨357, true, (19787/125000)⟩, ⟨369, true, (151477/1000000)⟩, ⟨36, true, (183169/1000000)⟩, ⟨47, true, (7949/62500)⟩, ⟨79, true, (24813/250000)⟩, ⟨137, true, (160333/1000000)⟩, ⟨359, true, (41191/250000)⟩, ⟨14, true, (129649/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [50, 79, 83, 93, 46, 16, 45], ⟨256, true, (5371/31250)⟩⟩, ⟨.polynomial 19, [82, 94, 89, 88, 49, 79, 62], ⟨237, true, (99713/500000)⟩⟩, ⟨.polynomial 67, [102, 51, 97, 23, 15, 80, 40], ⟨129, true, (5559/40000)⟩⟩, ⟨.polynomial 56, [15, 76, 23, 91, 25, 84, 31], ⟨235, true, (208229/1000000)⟩⟩, ⟨.polynomial 57, [24, 43, 20, 85, 91, 77, 48], ⟨479, true, (153907/1000000)⟩⟩, ⟨.polynomial 24, [7, 103, 91], ⟨34, true, (369169/1000000)⟩⟩, ⟨.polynomial 68, [35, 10, 87], ⟨39, true, (397273/1000000)⟩⟩, ⟨.polynomial 25, [10, 103, 40], ⟨45, true, (384753/1000000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (384753/1000000)⟩, ⟨39, true, (397273/1000000)⟩, ⟨34, true, (369169/1000000)⟩, ⟨479, true, (153907/1000000)⟩, ⟨235, true, (208229/1000000)⟩, ⟨129, true, (5559/40000)⟩, ⟨237, true, (99713/500000)⟩, ⟨256, true, (5371/31250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨45, true, (384753/1000000)⟩, ⟨39, true, (397273/1000000)⟩, ⟨34, true, (369169/1000000)⟩, ⟨479, true, (153907/1000000)⟩, ⟨235, true, (208229/1000000)⟩, ⟨129, true, (5559/40000)⟩, ⟨237, true, (99713/500000)⟩, ⟨256, true, (5371/31250)⟩, ⟨357, true, (19787/125000)⟩, ⟨369, true, (151477/1000000)⟩, ⟨47, true, (7949/62500)⟩, ⟨79, true, (24813/250000)⟩, ⟨137, true, (160333/1000000)⟩, ⟨14, true, (129649/1000000)⟩, ⟨248, true, (137513/1000000)⟩, ⟨456, true, (20211/200000)⟩, ⟨389, true, (114317/1000000)⟩, ⟨358, true, (110621/1000000)⟩, ⟨234, true, (5357/40000)⟩, ⟨29, true, (13183/100000)⟩, ⟨145, true, (350569/1000000)⟩, ⟨347, true, (309019/1000000)⟩, ⟨247, true, (33709/100000)⟩, ⟨25, true, (183873/500000)⟩, ⟨24, true, (183873/500000)⟩, ⟨479, false, (87797/250000)⟩, ⟨347, false, (532727/1000000)⟩, ⟨67, true, (17667/125000)⟩, ⟨567, true, (26213/200000)⟩, ⟨457, true, (164569/1000000)⟩, ⟨26, true, (90873/500000)⟩, ⟨179, true, (65697/500000)⟩, ⟨269, false, (311247/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 27, 29, 33, 34, 36, 38, 39, 40, 41, 43, 47, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 26, [10, 11, 3], ⟨49, true, (380343/1000000)⟩⟩, ⟨.polynomial 27, [7, 63, 56], ⟨239, true, (192713/500000)⟩⟩, ⟨.polynomial 28, [68, 9, 17], ⟨245, true, (365927/1000000)⟩⟩, ⟨.polynomial 69, [63, 60, 18], ⟨345, true, (57411/200000)⟩⟩, ⟨.polynomial 70, [30, 59, 29], ⟨349, false, (158183/200000)⟩⟩, ⟨.polynomial 34, [57, 8, 36], ⟨149, true, (378301/1000000)⟩⟩, ⟨.polynomial 36, [4, 38], ⟨236, true, (75447/500000)⟩⟩, ⟨.polynomial 72, [25], ⟨123, true, (5357/40000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (5357/40000)⟩, ⟨236, true, (75447/500000)⟩, ⟨149, true, (378301/1000000)⟩, ⟨349, false, (158183/200000)⟩, ⟨345, true, (57411/200000)⟩, ⟨245, true, (365927/1000000)⟩, ⟨239, true, (192713/500000)⟩, ⟨49, true, (380343/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 37, [28], ⟨134, false, (649431/1000000)⟩⟩, ⟨.polynomial 38, [5], ⟨135, false, (142589/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [55, 76, 82, 40, 29, 51], ⟨269, false, (311227/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 77, 83, 41, 84, 3, 2], ⟨136, false, (221891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [57, 78, 84, 42, 12, 9], ⟨456, true, (50589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 79, 85, 43, 12, 78], ⟨469, true, (72401/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [58, 43, 84, 24, 83, 8, 62], ⟨179, true, (131453/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [48, 43, 42, 85, 59, 87], ⟨47, false, (416543/1000000)⟩⟩]
def state56 : List Endpoint := [⟨47, false, (416543/1000000)⟩, ⟨179, true, (131453/1000000)⟩, ⟨469, true, (72401/500000)⟩, ⟨456, true, (50589/500000)⟩, ⟨136, false, (221891/500000)⟩, ⟨269, false, (311227/500000)⟩, ⟨135, false, (142589/200000)⟩, ⟨134, false, (649431/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [59, 3, 23, 82, 84, 75, 33], ⟨368, true, (763/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 20, 79, 39, 91, 30, 86], ⟨17, true, (12111/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 21, 80, 40, 86, 77, 34], ⟨378, true, (50599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [57, 6, 76, 79, 94, 43, 42], ⟨26, true, (22723/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 7, 77, 80, 26, 42, 84], ⟨267, true, (75573/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [58, 6, 76, 33, 17, 41, 75], ⟨457, true, (32937/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 71, 74, 0, 46, 45, 96], ⟨27, true, (22723/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [59, 72, 75, 1, 61, 14], ⟨347, false, (532567/1000000)⟩⟩]
def state57 : List Endpoint := [⟨347, false, (532567/1000000)⟩, ⟨27, true, (22723/125000)⟩, ⟨457, true, (32937/200000)⟩, ⟨267, true, (75573/500000)⟩, ⟨26, true, (22723/125000)⟩, ⟨378, true, (50599/500000)⟩, ⟨17, true, (12111/125000)⟩, ⟨368, true, (763/8000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [59, 9, 27, 76, 26, 97, 25], ⟨37, true, (41047/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [60, 10, 28, 77, 60], ⟨479, false, (351129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [60, 72, 12, 76, 47, 7, 81], ⟨367, true, (123053/1000000)⟩⟩, ⟨.polynomial 40, [7, 99, 93], ⟨24, true, (45973/125000)⟩⟩, ⟨.polynomial 41, [5, 98, 92], ⟨25, true, (45973/125000)⟩⟩, ⟨.polynomial 59, [4, 99, 37], ⟨35, true, (456531/1000000)⟩⟩, ⟨.polynomial 60, [40, 100, 8], ⟨45, true, (384869/1000000)⟩⟩, ⟨.polynomial 73, [97, 38, 18], ⟨245, true, (7321/20000)⟩⟩]
def state58 : List Endpoint := [⟨245, true, (7321/20000)⟩, ⟨45, true, (384869/1000000)⟩, ⟨35, true, (456531/1000000)⟩, ⟨25, true, (45973/125000)⟩, ⟨24, true, (45973/125000)⟩, ⟨367, true, (123053/1000000)⟩, ⟨479, false, (351129/1000000)⟩, ⟨37, true, (41047/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨245, true, (7321/20000)⟩, ⟨45, true, (384869/1000000)⟩, ⟨35, true, (456531/1000000)⟩, ⟨25, true, (45973/125000)⟩, ⟨24, true, (45973/125000)⟩, ⟨367, true, (123053/1000000)⟩, ⟨479, false, (351129/1000000)⟩, ⟨37, true, (41047/200000)⟩, ⟨347, false, (532567/1000000)⟩, ⟨457, true, (32937/200000)⟩, ⟨267, true, (75573/500000)⟩, ⟨26, true, (22723/125000)⟩, ⟨17, true, (12111/125000)⟩, ⟨368, true, (763/8000)⟩, ⟨47, false, (416543/1000000)⟩, ⟨179, true, (131453/1000000)⟩, ⟨469, true, (72401/500000)⟩, ⟨456, true, (50589/500000)⟩, ⟨136, false, (221891/500000)⟩, ⟨269, false, (311227/500000)⟩, ⟨135, false, (142589/200000)⟩, ⟨134, false, (649431/1000000)⟩, ⟨236, true, (75447/500000)⟩, ⟨349, false, (158183/200000)⟩, ⟨239, true, (192713/500000)⟩, ⟨479, true, (153907/1000000)⟩, ⟨235, true, (208229/1000000)⟩, ⟨129, true, (5559/40000)⟩, ⟨237, true, (99713/500000)⟩, ⟨357, true, (19787/125000)⟩, ⟨369, true, (151477/1000000)⟩, ⟨137, true, (160333/1000000)⟩, ⟨248, true, (137513/1000000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 35, 36, 37, 38, 40, 41, 44, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 44, [65, 10, 50], ⟨247, true, (168573/500000)⟩⟩, ⟨.polynomial 74, [60, 57, 18], ⟨345, true, (143589/500000)⟩⟩, ⟨.polynomial 45, [61, 7, 52], ⟨347, true, (309053/1000000)⟩⟩, ⟨.polynomial 46, [62, 33, 19], ⟨349, true, (389279/1000000)⟩⟩, ⟨.polynomial 61, [35, 58, 19], ⟨139, true, (192393/500000)⟩⟩, ⟨.polynomial 47, [14, 56, 53], ⟨145, true, (70137/200000)⟩⟩, ⟨.polynomial 0, [57, 31, 21], ⟨149, true, (9459/25000)⟩⟩, ⟨.polynomial 48, [56, 23, 52], ⟨489, true, (165401/500000)⟩⟩]
def state59 : List Endpoint := [⟨489, true, (165401/500000)⟩, ⟨149, true, (9459/25000)⟩, ⟨145, true, (70137/200000)⟩, ⟨139, true, (192393/500000)⟩, ⟨349, true, (389279/1000000)⟩, ⟨347, true, (309053/1000000)⟩, ⟨345, true, (143589/500000)⟩, ⟨247, true, (168573/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 1, [12, 35, 81, 72, 49], ⟨29, true, (131951/1000000)⟩⟩, ⟨.polynomial 3, [76, 73, 33, 41, 47], ⟨234, true, (26821/200000)⟩⟩, ⟨.polynomial 62, [67, 23, 66, 65, 28], ⟨358, true, (55351/500000)⟩⟩, ⟨.polynomial 63, [66, 41, 6, 24, 29], ⟨389, true, (114439/1000000)⟩⟩, ⟨.polynomial 64, [13, 77, 83, 12, 56], ⟨456, true, (10121/100000)⟩⟩, ⟨.polynomial 6, [3, 5, 77, 71, 36], ⟨248, true, (137693/1000000)⟩⟩, ⟨.polynomial 7, [87, 7, 82, 80, 53], ⟨14, true, (129709/1000000)⟩⟩, ⟨.polynomial 51, [39, 68, 77, 11, 55], ⟨359, true, (20601/125000)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (20601/125000)⟩, ⟨14, true, (129709/1000000)⟩, ⟨248, true, (137693/1000000)⟩, ⟨456, true, (10121/100000)⟩, ⟨389, true, (114439/1000000)⟩, ⟨358, true, (55351/500000)⟩, ⟨234, true, (26821/200000)⟩, ⟨29, true, (131951/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 11, [76, 85, 67, 18, 13, 86, 59], ⟨137, true, (160391/1000000)⟩⟩, ⟨.polynomial 65, [64, 24, 12, 86, 1, 29, 37], ⟨79, true, (49681/500000)⟩⟩, ⟨.polynomial 75, [3, 47, 69, 20, 30, 16, 38], ⟨47, true, (63689/500000)⟩⟩, ⟨.polynomial 66, [23, 75, 20, 41, 22, 78, 61], ⟨36, true, (183307/1000000)⟩⟩, ⟨.polynomial 14, [73, 42, 82, 79, 84, 76, 62], ⟨369, true, (151481/1000000)⟩⟩, ⟨.polynomial 15, [21, 75, 74, 49, 83, 18, 61], ⟨357, true, (1267/8000)⟩⟩, ⟨.polynomial 54, [48, 74, 78, 88, 44, 16, 43], ⟨256, true, (172077/1000000)⟩⟩, ⟨.polynomial 67, [96, 48, 91, 22, 14, 74, 37], ⟨129, true, (27819/200000)⟩⟩]
def state61 : List Endpoint := [⟨129, true, (27819/200000)⟩, ⟨256, true, (172077/1000000)⟩, ⟨357, true, (1267/8000)⟩, ⟨369, true, (151481/1000000)⟩, ⟨36, true, (183307/1000000)⟩, ⟨47, true, (63689/500000)⟩, ⟨79, true, (49681/500000)⟩, ⟨137, true, (160391/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [14, 70, 22, 85, 24, 78, 30], ⟨235, true, (52133/250000)⟩⟩, ⟨.polynomial 57, [23, 40, 19, 79, 85, 71, 45], ⟨479, true, (77029/500000)⟩⟩, ⟨.polynomial 24, [6, 97, 85], ⟨34, true, (369307/1000000)⟩⟩, ⟨.polynomial 68, [34, 9, 81], ⟨39, true, (397597/1000000)⟩⟩, ⟨.polynomial 25, [9, 97, 37], ⟨45, true, (385063/1000000)⟩⟩, ⟨.polynomial 26, [10, 11, 3], ⟨49, true, (190399/500000)⟩⟩, ⟨.polynomial 28, [95, 7, 17], ⟨245, true, (366287/1000000)⟩⟩, ⟨.polynomial 69, [90, 87, 18], ⟨345, true, (28721/100000)⟩⟩]
def state62 : List Endpoint := [⟨345, true, (28721/100000)⟩, ⟨245, true, (366287/1000000)⟩, ⟨49, true, (190399/500000)⟩, ⟨45, true, (385063/1000000)⟩, ⟨39, true, (397597/1000000)⟩, ⟨34, true, (369307/1000000)⟩, ⟨479, true, (77029/500000)⟩, ⟨235, true, (52133/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨345, true, (28721/100000)⟩, ⟨245, true, (366287/1000000)⟩, ⟨49, true, (190399/500000)⟩, ⟨45, true, (385063/1000000)⟩, ⟨39, true, (397597/1000000)⟩, ⟨34, true, (369307/1000000)⟩, ⟨479, true, (77029/500000)⟩, ⟨235, true, (52133/250000)⟩, ⟨129, true, (27819/200000)⟩, ⟨256, true, (172077/1000000)⟩, ⟨357, true, (1267/8000)⟩, ⟨369, true, (151481/1000000)⟩, ⟨47, true, (63689/500000)⟩, ⟨137, true, (160391/1000000)⟩, ⟨14, true, (129709/1000000)⟩, ⟨248, true, (137693/1000000)⟩, ⟨389, true, (114439/1000000)⟩, ⟨358, true, (55351/500000)⟩, ⟨234, true, (26821/200000)⟩, ⟨29, true, (131951/1000000)⟩, ⟨145, true, (70137/200000)⟩, ⟨347, true, (309053/1000000)⟩, ⟨247, true, (168573/500000)⟩, ⟨25, true, (45973/125000)⟩, ⟨24, true, (45973/125000)⟩, ⟨479, false, (351129/1000000)⟩, ⟨347, false, (532567/1000000)⟩, ⟨457, true, (32937/200000)⟩, ⟨26, true, (22723/125000)⟩, ⟨179, true, (131453/1000000)⟩, ⟨269, false, (311227/500000)⟩, ⟨239, true, (192713/500000)⟩, ⟨237, true, (99713/500000)⟩, ⟨489, false, (44601930313/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 20, 21, 22, 23, 26, 29, 31, 35, 36, 38, 40, 41, 43, 47, 51, 56, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 70, [26, 54, 25], ⟨349, false, (98837/125000)⟩⟩, ⟨.polynomial 34, [52, 7, 30], ⟨149, true, (378511/1000000)⟩⟩, ⟨.polynomial 36, [33, 32], ⟨236, true, (150909/1000000)⟩⟩, ⟨.polynomial 72, [21], ⟨123, true, (26821/200000)⟩⟩, ⟨.polynomial 37, [24], ⟨134, false, (129863/200000)⟩⟩, ⟨.polynomial 38, [5], ⟨135, false, (71279/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [50, 71, 77, 34, 25, 46], ⟨269, false, (311219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [51, 72, 78, 35, 79, 3, 2], ⟨136, false, (443673/1000000)⟩⟩]
def state63 : List Endpoint := [⟨136, false, (443673/1000000)⟩, ⟨269, false, (311219/500000)⟩, ⟨135, false, (71279/100000)⟩, ⟨134, false, (129863/200000)⟩, ⟨123, true, (26821/200000)⟩, ⟨236, true, (150909/1000000)⟩, ⟨149, true, (378511/1000000)⟩, ⟨349, false, (98837/125000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [52, 73, 79, 36, 11, 9], ⟨456, true, (25317/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 74, 80, 37, 11, 73], ⟨469, true, (4527/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [53, 37, 79, 22, 78, 8, 57], ⟨179, true, (131481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 2, 20, 76, 78, 69, 28], ⟨368, true, (19077/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 18, 73, 34, 85, 26, 80], ⟨17, true, (48447/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 19, 74, 35, 80, 71, 29], ⟨378, true, (50623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [51, 5, 70, 73, 88, 38, 37], ⟨26, true, (45449/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [52, 6, 71, 74, 47, 37, 78], ⟨267, true, (37793/250000)⟩⟩]
def state64 : List Endpoint := [⟨267, true, (37793/250000)⟩, ⟨26, true, (45449/250000)⟩, ⟨378, true, (50623/500000)⟩, ⟨17, true, (48447/500000)⟩, ⟨368, true, (19077/200000)⟩, ⟨179, true, (131481/1000000)⟩, ⟨469, true, (4527/31250)⟩, ⟨456, true, (25317/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [52, 5, 70, 29, 16, 36, 69], ⟨457, true, (82369/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [52, 65, 68, 0, 41, 40, 90], ⟨27, true, (45449/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [53, 66, 69, 1, 55, 13], ⟨347, false, (532489/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [53, 8, 25, 70, 24, 91, 23], ⟨37, true, (51333/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [54, 9, 26, 71, 54], ⟨479, false, (351101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [54, 66, 11, 70, 42, 7, 75], ⟨367, true, (30767/250000)⟩⟩, ⟨.polynomial 40, [7, 93, 87], ⟨24, true, (91949/250000)⟩⟩, ⟨.polynomial 41, [5, 92, 86], ⟨25, true, (91949/250000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (91949/250000)⟩, ⟨24, true, (91949/250000)⟩, ⟨367, true, (30767/250000)⟩, ⟨479, false, (351101/1000000)⟩, ⟨37, true, (51333/250000)⟩, ⟨347, false, (532489/1000000)⟩, ⟨27, true, (45449/250000)⟩, ⟨457, true, (82369/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 59, [4, 93, 34], ⟨35, true, (456707/1000000)⟩⟩, ⟨.polynomial 60, [37, 94, 8], ⟨45, true, (96279/250000)⟩⟩, ⟨.polynomial 73, [91, 35, 17], ⟨245, true, (73269/200000)⟩⟩, ⟨.polynomial 44, [92, 11, 77], ⟨247, true, (84293/250000)⟩⟩, ⟨.polynomial 74, [87, 84, 19], ⟨345, true, (71817/250000)⟩⟩, ⟨.polynomial 45, [88, 7, 79], ⟨347, true, (77267/250000)⟩⟩, ⟨.polynomial 46, [89, 41, 20], ⟨349, true, (77869/200000)⟩⟩, ⟨.polynomial 61, [44, 85, 20], ⟨139, true, (48109/125000)⟩⟩]
def state66 : List Endpoint := [⟨139, true, (48109/125000)⟩, ⟨349, true, (77869/200000)⟩, ⟨347, true, (77267/250000)⟩, ⟨345, true, (71817/250000)⟩, ⟨247, true, (84293/250000)⟩, ⟨245, true, (73269/200000)⟩, ⟨45, true, (96279/250000)⟩, ⟨35, true, (456707/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨139, true, (48109/125000)⟩, ⟨349, true, (77869/200000)⟩, ⟨347, true, (77267/250000)⟩, ⟨345, true, (71817/250000)⟩, ⟨247, true, (84293/250000)⟩, ⟨245, true, (73269/200000)⟩, ⟨45, true, (96279/250000)⟩, ⟨35, true, (456707/1000000)⟩, ⟨25, true, (91949/250000)⟩, ⟨24, true, (91949/250000)⟩, ⟨479, false, (351101/1000000)⟩, ⟨37, true, (51333/250000)⟩, ⟨347, false, (532489/1000000)⟩, ⟨457, true, (82369/500000)⟩, ⟨26, true, (45449/250000)⟩, ⟨17, true, (48447/500000)⟩, ⟨368, true, (19077/200000)⟩, ⟨179, true, (131481/1000000)⟩, ⟨469, true, (4527/31250)⟩, ⟨136, false, (443673/1000000)⟩, ⟨269, false, (311219/500000)⟩, ⟨135, false, (71279/100000)⟩, ⟨134, false, (129863/200000)⟩, ⟨236, true, (150909/1000000)⟩, ⟨349, false, (98837/125000)⟩, ⟨479, true, (77029/500000)⟩, ⟨235, true, (52133/250000)⟩, ⟨129, true, (27819/200000)⟩, ⟨357, true, (1267/8000)⟩, ⟨248, true, (137693/1000000)⟩, ⟨239, true, (192713/500000)⟩, ⟨237, true, (99713/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 38, 39, 40, 42, 47, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 47, [13, 48, 45], ⟨145, true, (175369/500000)⟩⟩, ⟨.polynomial 0, [49, 26, 18], ⟨149, true, (378539/1000000)⟩⟩, ⟨.polynomial 48, [48, 20, 44], ⟨489, true, (20679/62500)⟩⟩, ⟨.polynomial 1, [12, 30, 73, 64, 41], ⟨29, true, (132003/1000000)⟩⟩, ⟨.polynomial 3, [68, 65, 34, 33, 39], ⟨234, true, (26837/200000)⟩⟩, ⟨.polynomial 62, [59, 21, 58, 57, 24], ⟨358, true, (110739/1000000)⟩⟩, ⟨.polynomial 64, [12, 68, 74, 11, 47], ⟨456, true, (101283/1000000)⟩⟩, ⟨.polynomial 6, [2, 4, 68, 62, 31], ⟨248, true, (8611/62500)⟩⟩]
def state67 : List Endpoint := [⟨248, true, (8611/62500)⟩, ⟨456, true, (101283/1000000)⟩, ⟨358, true, (110739/1000000)⟩, ⟨234, true, (26837/200000)⟩, ⟨29, true, (132003/1000000)⟩, ⟨489, true, (20679/62500)⟩, ⟨149, true, (378539/1000000)⟩, ⟨145, true, (175369/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 7, [78, 6, 73, 71, 44], ⟨14, true, (64869/500000)⟩⟩, ⟨.polynomial 51, [39, 59, 68, 10, 46], ⟨359, true, (164829/1000000)⟩⟩, ⟨.polynomial 11, [67, 76, 58, 17, 12, 77, 50], ⟨137, true, (160417/1000000)⟩⟩, ⟨.polynomial 65, [55, 22, 11, 77, 1, 26, 32], ⟨79, true, (24853/250000)⟩⟩, ⟨.polynomial 75, [3, 40, 60, 19, 27, 15, 33], ⟨47, true, (15933/125000)⟩⟩, ⟨.polynomial 66, [22, 66, 19, 36, 21, 69, 52], ⟨36, true, (183373/1000000)⟩⟩, ⟨.polynomial 15, [19, 65, 64, 45, 73, 16, 51], ⟨357, true, (158411/1000000)⟩⟩, ⟨.polynomial 54, [41, 64, 68, 78, 38, 14, 37], ⟨256, true, (43043/250000)⟩⟩]
def state68 : List Endpoint := [⟨256, true, (43043/250000)⟩, ⟨357, true, (158411/1000000)⟩, ⟨36, true, (183373/1000000)⟩, ⟨47, true, (15933/125000)⟩, ⟨79, true, (24853/250000)⟩, ⟨137, true, (160417/1000000)⟩, ⟨359, true, (164829/1000000)⟩, ⟨14, true, (64869/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [73, 58, 14, 32, 16, 62, 40], ⟨168, true, (140851/1000000)⟩⟩, ⟨.polynomial 56, [12, 60, 20, 75, 22, 68, 27], ⟨235, true, (6521/31250)⟩⟩, ⟨.polynomial 57, [21, 35, 17, 69, 75, 61, 39], ⟨479, true, (77063/500000)⟩⟩, ⟨.polynomial 24, [5, 87, 75], ⟨34, true, (369373/1000000)⟩⟩, ⟨.polynomial 68, [31, 8, 71], ⟨39, true, (24859/62500)⟩⟩, ⟨.polynomial 25, [8, 87, 34], ⟨45, true, (192601/500000)⟩⟩, ⟨.polynomial 28, [84, 6, 15], ⟨245, true, (73291/200000)⟩⟩, ⟨.polynomial 69, [79, 76, 16], ⟨345, true, (287283/1000000)⟩⟩]
def state69 : List Endpoint := [⟨345, true, (287283/1000000)⟩, ⟨245, true, (73291/200000)⟩, ⟨45, true, (192601/500000)⟩, ⟨39, true, (24859/62500)⟩, ⟨34, true, (369373/1000000)⟩, ⟨479, true, (77063/500000)⟩, ⟨235, true, (6521/31250)⟩, ⟨168, true, (140851/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨345, true, (287283/1000000)⟩, ⟨245, true, (73291/200000)⟩, ⟨45, true, (192601/500000)⟩, ⟨39, true, (24859/62500)⟩, ⟨34, true, (369373/1000000)⟩, ⟨479, true, (77063/500000)⟩, ⟨235, true, (6521/31250)⟩, ⟨168, true, (140851/1000000)⟩, ⟨256, true, (43043/250000)⟩, ⟨357, true, (158411/1000000)⟩, ⟨47, true, (15933/125000)⟩, ⟨137, true, (160417/1000000)⟩, ⟨14, true, (64869/500000)⟩, ⟨248, true, (8611/62500)⟩, ⟨358, true, (110739/1000000)⟩, ⟨29, true, (132003/1000000)⟩, ⟨145, true, (175369/500000)⟩, ⟨247, true, (84293/250000)⟩, ⟨25, true, (91949/250000)⟩, ⟨24, true, (91949/250000)⟩, ⟨479, false, (351101/1000000)⟩, ⟨347, false, (532489/1000000)⟩, ⟨457, true, (82369/500000)⟩, ⟨26, true, (45449/250000)⟩, ⟨179, true, (131481/1000000)⟩, ⟨269, false, (311219/500000)⟩, ⟨239, true, (192713/500000)⟩, ⟨237, true, (99713/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 18, 20, 23, 28, 32, 33, 34, 36, 37, 38, 41, 44, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 70, [21, 46, 20], ⟨349, false, (79059/100000)⟩⟩, ⟨.polynomial 34, [44, 6, 25], ⟨149, true, (378607/1000000)⟩⟩, ⟨.polynomial 36, [28, 27], ⟨236, true, (30183/200000)⟩⟩, ⟨.polynomial 37, [19], ⟨134, false, (324631/500000)⟩⟩, ⟨.polynomial 38, [4], ⟨135, false, (712717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [41, 59, 64, 28, 20, 38], ⟨269, false, (622431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [42, 60, 65, 29, 8, 7], ⟨456, true, (10131/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [42, 29, 65, 17, 64, 5, 46], ⟨179, true, (65747/500000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (65747/500000)⟩, ⟨456, true, (10131/100000)⟩, ⟨269, false, (622431/1000000)⟩, ⟨135, false, (712717/1000000)⟩, ⟨134, false, (324631/500000)⟩, ⟨236, true, (30183/200000)⟩, ⟨149, true, (378607/1000000)⟩, ⟨349, false, (79059/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [42, 1, 16, 62, 64, 56, 22], ⟨368, true, (9539/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 14, 60, 26, 70, 21, 66], ⟨17, true, (48449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [40, 3, 57, 59, 72, 29, 28], ⟨26, true, (909/5000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [41, 4, 58, 60, 38, 28, 63], ⟨267, true, (9449/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [41, 4, 58, 23, 12, 28, 57], ⟨457, true, (164763/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [42, 5, 59, 24, 4, 20, 50], ⟨678, true, (1561/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 6, 19, 57, 18, 74, 17], ⟨37, true, (205377/1000000)⟩⟩, ⟨.polynomial 59, [0, 73, 24], ⟨35, true, (114197/250000)⟩⟩]
def state71 : List Endpoint := [⟨35, true, (114197/250000)⟩, ⟨37, true, (205377/1000000)⟩, ⟨678, true, (1561/15625)⟩, ⟨457, true, (164763/1000000)⟩, ⟨267, true, (9449/62500)⟩, ⟨26, true, (909/5000)⟩, ⟨17, true, (48449/500000)⟩, ⟨368, true, (9539/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 60, [26, 74, 3], ⟨45, true, (385227/1000000)⟩⟩, ⟨.polynomial 73, [71, 25, 10], ⟨245, true, (183241/500000)⟩⟩, ⟨.polynomial 44, [72, 6, 60], ⟨247, true, (10537/31250)⟩⟩, ⟨.polynomial 74, [68, 66, 12], ⟨345, true, (28731/100000)⟩⟩, ⟨.polynomial 47, [7, 63, 60], ⟨145, true, (350763/1000000)⟩⟩, ⟨.polynomial 0, [64, 26, 13], ⟨149, true, (18931/50000)⟩⟩, ⟨.polynomial 77, [64, 63, 8], ⟨478, true, (17869/62500)⟩⟩, ⟨.polynomial 3, [79, 76, 49, 36, 54], ⟨234, true, (134221/1000000)⟩⟩]
def state72 : List Endpoint := [⟨234, true, (134221/1000000)⟩, ⟨478, true, (17869/62500)⟩, ⟨149, true, (18931/50000)⟩, ⟨145, true, (350763/1000000)⟩, ⟨345, true, (28731/100000)⟩, ⟨247, true, (10537/31250)⟩, ⟨245, true, (183241/500000)⟩, ⟨45, true, (385227/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨234, true, (134221/1000000)⟩, ⟨478, true, (17869/62500)⟩, ⟨149, true, (18931/50000)⟩, ⟨145, true, (350763/1000000)⟩, ⟨345, true, (28731/100000)⟩, ⟨247, true, (10537/31250)⟩, ⟨245, true, (183241/500000)⟩, ⟨45, true, (385227/1000000)⟩, ⟨35, true, (114197/250000)⟩, ⟨457, true, (164763/1000000)⟩, ⟨26, true, (909/5000)⟩, ⟨17, true, (48449/500000)⟩, ⟨368, true, (9539/100000)⟩, ⟨179, true, (65747/500000)⟩, ⟨269, false, (622431/1000000)⟩, ⟨135, false, (712717/1000000)⟩, ⟨134, false, (324631/500000)⟩, ⟨236, true, (30183/200000)⟩, ⟨349, false, (79059/100000)⟩, ⟨235, true, (6521/31250)⟩, ⟨357, true, (158411/1000000)⟩, ⟨239, true, (192713/500000)⟩, ⟨237, true, (99713/500000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 30, 33, 50, 51, 54, 56, 60, 61, 62, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 64, [7, 39, 44, 6, 25], ⟨456, true, (101317/1000000)⟩⟩, ⟨.polynomial 7, [46, 3, 43, 41, 25], ⟨14, true, (129751/1000000)⟩⟩, ⟨.polynomial 75, [0, 22, 31, 10, 13, 6, 17], ⟨47, true, (25501/200000)⟩⟩, ⟨.polynomial 54, [22, 33, 35, 43, 20, 6, 19], ⟨256, true, (34443/200000)⟩⟩, ⟨.polynomial 78, [4, 30, 42, 16, 25, 32, 22], ⟨268, true, (144863/1000000)⟩⟩, ⟨.polynomial 57, [9, 18, 8, 36, 40, 32, 20], ⟨479, true, (77079/500000)⟩⟩, ⟨.polynomial 25, [3, 49, 15], ⟨45, true, (96317/250000)⟩⟩, ⟨.polynomial 28, [46, 3, 6], ⟨245, true, (91633/250000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (91633/250000)⟩, ⟨45, true, (96317/250000)⟩, ⟨479, true, (77079/500000)⟩, ⟨268, true, (144863/1000000)⟩, ⟨256, true, (34443/200000)⟩, ⟨47, true, (25501/200000)⟩, ⟨14, true, (129751/1000000)⟩, ⟨456, true, (101317/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 34, [37, 2, 21], ⟨149, true, (94663/250000)⟩⟩, ⟨.polynomial 36, [30, 23], ⟨236, true, (75459/500000)⟩⟩, ⟨.polynomial 37, [13], ⟨134, false, (649237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [36, 50, 55, 21, 4, 3], ⟨456, true, (101329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [35, 0, 44, 46, 34, 17, 49], ⟨267, true, (15119/100000)⟩⟩]
def state74 : List Endpoint := [⟨267, true, (15119/100000)⟩, ⟨456, true, (101329/1000000)⟩, ⟨134, false, (649237/1000000)⟩, ⟨236, true, (75459/500000)⟩, ⟨149, true, (94663/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-192713/500000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((649237/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-94663/250000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-75459/500000),[])]
def factor6 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-17869/62500),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-15119/100000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-34443/200000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-144863/1000000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (192713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((192713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (649237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((649237/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (94663/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((94663/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (75459/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((75459/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (17869/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((17869/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (15119/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((15119/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (34443/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((34443/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (144863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((144863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124421/1000000),(574071/1000000)), ((126617/1000000),(122087/250000)), ((31981/62500),(109173/125000)), ((425929/1000000),(214729/250000)), ((425739/1000000),(109173/125000)), ((425929/1000000),(214729/250000)), ((270603/500000),(220/251)), ((112441/500000),(732517/1000000)), ((104919/500000),(122397/200000)), ((518739/1000000),(437793/500000)), ((138057/200000),1), ((62207/500000),(504757/1000000)), ((126617/1000000),(548431/1000000)), ((804391/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(491069/1000000)), ((508931/1000000),(220/251)), ((23343/55000),(433083/500000)), ((23343/55000),(220/251)), ((23343/55000),(108183/125000)), ((1077/4000),(220/251)), ((8017/40000),(74633/100000)), ((140243/1000000),(164073/250000)), ((258709/500000),(220/251)), ((684231/1000000),1), ((31/251),(516207/1000000)), ((31/251),(553493/1000000)), ((80307/100000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(491069/1000000)⟩, ⟨0,2,true,(508931/1000000)⟩, ⟨1,12,false,(553493/1000000)⟩, ⟨2,10,true,(684231/1000000)⟩, ⟨3,3,false,(433083/500000)⟩, ⟨4,5,false,(108183/125000)⟩, ⟨4,13,true,(80307/100000)⟩, ⟨5,7,true,(8017/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(491069/1000000)), ((508931/1000000),(220/251)), ((23343/55000),(433083/500000)), ((23343/55000),(220/251)), ((23343/55000),(108183/125000)), ((67357/125000),(220/251)), ((111901/500000),(368639/500000)), ((41141/200000),(38523/62500)), ((258709/500000),(220/251)), ((684231/1000000),1), ((31/251),(516207/1000000)), ((31/251),(553493/1000000)), ((80307/100000),1)]
def cutGroup1 : List Cut := [⟨6,8,false,(619419/1000000)⟩, ⟨7,6,true,(138617/500000)⟩, ⟨8,6,true,(356031/1000000)⟩, ⟨9,8,true,(41141/200000)⟩, ⟨10,6,true,(67357/125000)⟩, ⟨11,8,false,(38523/62500)⟩, ⟨12,7,true,(111901/500000)⟩, ⟨13,7,false,(368639/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(57469/100000)), ((3917/31250),(491069/1000000)), ((508931/1000000),(27333/31250)), ((42531/100000),(108183/125000)), ((23343/55000),(27333/31250)), ((23343/55000),(108183/125000)), ((67357/125000),(220/251)), ((111901/500000),(368639/500000)), ((41141/200000),(38523/62500)), ((258709/500000),(220/251)), ((684231/1000000),1), ((31/251),(254929/500000)), ((3917/31250),(553493/1000000)), ((80307/100000),1)]
def cutGroup2 : List Cut := [⟨14,3,false,(108183/125000)⟩, ⟨15,2,false,(27333/31250)⟩, ⟨16,4,false,(27333/31250)⟩, ⟨17,12,true,(3917/31250)⟩, ⟨18,1,true,(3917/31250)⟩, ⟨19,3,true,(42531/100000)⟩, ⟨20,0,false,(57469/100000)⟩, ⟨21,11,false,(254929/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124113/1000000),(57469/100000)), ((62723/500000),(48923/100000)), ((63859/125000),(27333/31250)), ((42531/100000),(108183/125000)), ((23343/55000),(27333/31250)), ((42531/100000),(108183/125000)), ((67357/125000),(220/251)), ((111901/500000),(368639/500000)), ((41141/200000),(38523/62500)), ((258709/500000),(220/251)), ((684231/1000000),1), ((12413/100000),(254929/500000)), ((62723/500000),(54997/100000)), ((80307/100000),1)]
def cutGroup3 : List Cut := [⟨22,5,true,(42531/100000)⟩, ⟨23,0,true,(124113/1000000)⟩, ⟨24,1,true,(62723/500000)⟩, ⟨25,12,true,(62723/500000)⟩, ⟨26,11,true,(12413/100000)⟩, ⟨0,1,false,(48923/100000)⟩, ⟨0,2,true,(63859/125000)⟩, ⟨1,12,false,(54997/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124113/1000000),(57469/100000)), ((62723/500000),(48923/100000)), ((63859/125000),(874551/1000000)), ((42531/100000),(431817/500000)), ((23343/55000),(27333/31250)), ((42531/100000),(860921/1000000)), ((67357/125000),(220/251)), ((111901/500000),(368639/500000)), ((41141/200000),(38523/62500)), ((51831/100000),(87587/100000)), ((344241/500000),1), ((12413/100000),(508731/1000000)), ((62723/500000),(54997/100000)), ((401981/500000),1)]
def cutGroup4 : List Cut := [⟨2,2,false,(874551/1000000)⟩, ⟨2,10,true,(344241/500000)⟩, ⟨3,3,false,(431817/500000)⟩, ⟨4,5,false,(860921/1000000)⟩, ⟨4,13,true,(401981/500000)⟩, ⟨6,11,false,(508731/1000000)⟩, ⟨27,9,false,(87587/100000)⟩, ⟨28,9,true,(51831/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31037/250000),(57469/100000)), ((62723/500000),(48923/100000)), ((63859/125000),(874551/1000000)), ((42531/100000),(860921/1000000)), ((23343/55000),(874551/1000000)), ((42531/100000),(860921/1000000)), ((540131/1000000),(220/251)), ((449/2000),(183737/250000)), ((41717/200000),(306659/500000)), ((51831/100000),(87587/100000)), ((344241/500000),1), ((12413/100000),(508731/1000000)), ((62723/500000),(54997/100000)), ((401981/500000),1)]
def cutGroup5 : List Cut := [⟨9,8,true,(41717/200000)⟩, ⟨10,6,true,(540131/1000000)⟩, ⟨11,8,false,(306659/500000)⟩, ⟨12,7,true,(449/2000)⟩, ⟨13,7,false,(183737/250000)⟩, ⟨14,3,false,(860921/1000000)⟩, ⟨29,4,false,(874551/1000000)⟩, ⟨30,0,true,(31037/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31037/250000),(574261/1000000)), ((63113/500000),(48923/100000)), ((63859/125000),(436887/500000)), ((425739/1000000),(860921/1000000)), ((42531/100000),(436887/500000)), ((42531/100000),(860921/1000000)), ((540131/1000000),(220/251)), ((449/2000),(183737/250000)), ((41717/200000),(306659/500000)), ((51831/100000),(87587/100000)), ((344241/500000),1), ((31037/250000),(508731/1000000)), ((63113/500000),(54997/100000)), ((401981/500000),1)]
def cutGroup6 : List Cut := [⟨31,11,true,(31037/250000)⟩, ⟨15,2,false,(436887/500000)⟩, ⟨16,4,false,(436887/500000)⟩, ⟨17,12,true,(63113/500000)⟩, ⟨18,1,true,(63113/500000)⟩, ⟨32,4,true,(42531/100000)⟩, ⟨19,3,true,(425739/1000000)⟩, ⟨20,0,false,(574261/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62203/500000),(574261/1000000)), ((12627/100000),(122087/250000)), ((31981/62500),(436887/500000)), ((425739/1000000),(860921/1000000)), ((42531/100000),(436887/500000)), ((425739/1000000),(860921/1000000)), ((540131/1000000),(220/251)), ((449/2000),(183737/250000)), ((41717/200000),(306659/500000)), ((51831/100000),(87587/100000)), ((344241/500000),1), ((62207/500000),(253171/500000)), ((12627/100000),(54997/100000)), ((401981/500000),1)]
def cutGroup7 : List Cut := [⟨21,11,false,(253171/500000)⟩, ⟨22,5,true,(425739/1000000)⟩, ⟨23,0,true,(62203/500000)⟩, ⟨24,1,true,(12627/100000)⟩, ⟨25,12,true,(12627/100000)⟩, ⟨26,11,true,(62207/500000)⟩, ⟨0,1,false,(122087/250000)⟩, ⟨0,2,true,(31981/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62203/500000),(574261/1000000)), ((12627/100000),(122087/250000)), ((31981/62500),(873729/1000000)), ((425739/1000000),(860921/1000000)), ((42531/100000),(436887/500000)), ((425739/1000000),(214729/250000)), ((540131/1000000),(220/251)), ((449/2000),(183737/250000)), ((41717/200000),(306659/500000)), ((518739/1000000),(437793/500000)), ((138057/200000),1), ((62207/500000),(101103/200000)), ((12627/100000),(548431/1000000)), ((804391/1000000),1)]
def cutGroup8 : List Cut := [⟨1,12,false,(548431/1000000)⟩, ⟨2,2,false,(873729/1000000)⟩, ⟨2,10,true,(138057/200000)⟩, ⟨4,5,false,(214729/250000)⟩, ⟨4,13,true,(804391/1000000)⟩, ⟨6,11,false,(101103/200000)⟩, ⟨27,9,false,(437793/500000)⟩, ⟨28,9,true,(518739/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62203/500000),(574261/1000000)), ((12627/100000),(122087/250000)), ((31981/62500),(873729/1000000)), ((425739/1000000),(214729/250000)), ((42531/100000),(873729/1000000)), ((425739/1000000),(214729/250000)), ((270603/500000),(220/251)), ((112441/500000),(732517/1000000)), ((104919/500000),(122397/200000)), ((518739/1000000),(437793/500000)), ((138057/200000),1), ((62207/500000),(101103/200000)), ((12627/100000),(548431/1000000)), ((804391/1000000),1)]
def cutGroup9 : List Cut := [⟨33,7,true,(56213/250000)⟩, ⟨9,8,true,(104919/500000)⟩, ⟨10,6,true,(270603/500000)⟩, ⟨11,8,false,(122397/200000)⟩, ⟨12,7,true,(112441/500000)⟩, ⟨13,7,false,(732517/1000000)⟩, ⟨14,3,false,(214729/250000)⟩, ⟨29,4,false,(873729/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124421/1000000),(574071/1000000)), ((126617/1000000),(122087/250000)), ((31981/62500),(109173/125000)), ((425929/1000000),(214729/250000)), ((425739/1000000),(109173/125000)), ((425739/1000000),(214729/250000)), ((270603/500000),(220/251)), ((112441/500000),(732517/1000000)), ((104919/500000),(122397/200000)), ((518739/1000000),(437793/500000)), ((138057/200000),1), ((62207/500000),(101103/200000)), ((126617/1000000),(548431/1000000)), ((804391/1000000),1)]
def cutGroup10 : List Cut := [⟨30,0,true,(124421/1000000)⟩, ⟨15,2,false,(109173/125000)⟩, ⟨16,4,false,(109173/125000)⟩, ⟨17,12,true,(126617/1000000)⟩, ⟨18,1,true,(126617/1000000)⟩, ⟨32,4,true,(425739/1000000)⟩, ⟨19,3,true,(425929/1000000)⟩, ⟨20,0,false,(574071/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,11,false,(504757/1000000)⟩, ⟨22,5,true,(425929/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-114291681/20000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7213582701/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8626286611/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((10196822217/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-36167482949/1000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-66167215009/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3527114503/250000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((1493319433/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-21172978117/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (4,1,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (204763628591/250000000000)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (746767/1000000)⟩, ⟨234, false, (160352531143/250000000000)⟩, ⟨49, false, (209350740391/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832953022787/1000000000000)⟩, ⟨34, false, (20571251637/25000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (342598695663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((342598695663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (574071/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((574071/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (574071/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((574071/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (204763628591/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((204763628591/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (140533460653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((140533460653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (873383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((873383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (134988562507/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((134988562507/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (873383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((873383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (214729/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((214729/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (746767/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((746767/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (160352531143/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((160352531143/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (209350740391/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((209350740391/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (832953022787/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((832953022787/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (20571251637/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((20571251637/25000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109466539347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109466539347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (425929/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-425929/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (425929/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-425929/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (462350579053/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-462350579053/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(-1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 5 3 1 7 9
def clause : Clause := [[(-1,[137, 459]), (-1,[179, 345]), (-1,[379, 145]), (1,[139, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (2,3,8,4,9) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 2 3 4 5
def clause : Clause := [[(-1,[234, 579]), (-1,[345, 279]), (-1,[245, 379]), (1,[235, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 8 4 9 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 31, 21], ⟨479, false, (388071/1000000)⟩⟩, ⟨.polynomial 1, [75, 49, 73, 52, 10], ⟨29, true, (13169/125000)⟩⟩, ⟨.polynomial 2, [62, 51, 59, 58, 10], ⟨235, true, (59417/500000)⟩⟩, ⟨.polynomial 3, [61, 54, 60, 55, 9], ⟨234, true, (103607/1000000)⟩⟩, ⟨.polynomial 4, [72, 55, 71, 58, 22], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [1, 38, 56, 50, 15], ⟨349, true, (294581/1000000)⟩⟩, ⟨.polynomial 6, [2, 33, 57, 47, 10], ⟨248, true, (28523/250000)⟩⟩, ⟨.polynomial 7, [4, 40, 56, 52, 17], ⟨359, true, (128829/1000000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (128829/1000000)⟩, ⟨248, true, (28523/250000)⟩, ⟨349, true, (294581/1000000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨234, true, (103607/1000000)⟩, ⟨235, true, (59417/500000)⟩, ⟨29, true, (13169/125000)⟩, ⟨479, false, (388071/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 38, 70, 63, 15], ⟨14, true, (60707/500000)⟩⟩, ⟨.polynomial 9, [62, 45, 55, 51, 8], ⟨237, true, (66861/500000)⟩⟩, ⟨.polynomial 10, [8, 40, 72, 61, 23], ⟨129, true, (56087/500000)⟩⟩, ⟨.polynomial 11, [62, 47, 57, 5, 22], ⟨479, true, (61557/500000)⟩⟩, ⟨.polynomial 12, [56, 76, 43, 83, 54, 78, 26], ⟨137, true, (9833/62500)⟩⟩, ⟨.polynomial 13, [84, 67, 52, 87, 78, 9, 23], ⟨36, true, (70907/500000)⟩⟩, ⟨.polynomial 14, [88, 53, 68, 85, 82, 11, 19], ⟨26, true, (142309/1000000)⟩⟩, ⟨.polynomial 15, [48, 74, 64, 58, 66, 54, 25], ⟨369, true, (71839/500000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (71839/500000)⟩, ⟨26, true, (142309/1000000)⟩, ⟨36, true, (70907/500000)⟩, ⟨137, true, (9833/62500)⟩, ⟨479, true, (61557/500000)⟩, ⟨129, true, (56087/500000)⟩, ⟨237, true, (66861/500000)⟩, ⟨14, true, (60707/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 52, 49, 6, 65, 58, 24], ⟨357, true, (133073/1000000)⟩⟩, ⟨.polynomial 17, [8, 53, 48, 86, 80, 11, 20], ⟨47, true, (93673/1000000)⟩⟩, ⟨.polynomial 18, [5, 51, 39, 63, 54, 53, 21], ⟨457, true, (96413/1000000)⟩⟩, ⟨.polynomial 19, [92, 50, 69, 10, 83, 74, 21], ⟨27, true, (33467/250000)⟩⟩, ⟨.polynomial 20, [91, 51, 3, 11, 84, 64, 22], ⟨37, true, (86023/500000)⟩⟩, ⟨.polynomial 21, [57, 76, 67, 65, 78, 52, 22], ⟨237, true, (183199/1000000)⟩⟩, ⟨.polynomial 22, [42, 77, 68, 54, 69, 53, 23], ⟨267, true, (25853/200000)⟩⟩, ⟨.polynomial 23, [45, 67, 59, 58, 15, 54, 24], ⟨357, true, (135069/1000000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (135069/1000000)⟩, ⟨267, true, (25853/200000)⟩, ⟨237, true, (183199/1000000)⟩, ⟨37, true, (86023/500000)⟩, ⟨27, true, (33467/250000)⟩, ⟨457, true, (96413/1000000)⟩, ⟨47, true, (93673/1000000)⟩, ⟨357, true, (133073/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [20, 47, 75, 63, 81, 58, 28], ⟨256, true, (122243/1000000)⟩⟩, ⟨.polynomial 25, [10, 93, 79], ⟨24, true, (328309/1000000)⟩⟩, ⟨.polynomial 26, [6, 90, 76], ⟨25, true, (79967/250000)⟩⟩, ⟨.polynomial 27, [13, 95, 70], ⟨34, true, (163907/500000)⟩⟩, ⟨.polynomial 28, [10, 92, 9], ⟨45, true, (141543/500000)⟩⟩, ⟨.polynomial 29, [11, 90, 17], ⟨49, true, (309787/1000000)⟩⟩, ⟨.polynomial 30, [8, 76, 66], ⟨239, true, (369199/1000000)⟩⟩, ⟨.polynomial 31, [85, 6, 65], ⟨245, true, (308243/1000000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (308243/1000000)⟩, ⟨239, true, (369199/1000000)⟩, ⟨49, true, (309787/1000000)⟩, ⟨45, true, (141543/500000)⟩, ⟨34, true, (163907/500000)⟩, ⟨25, true, (79967/250000)⟩, ⟨24, true, (328309/1000000)⟩, ⟨256, true, (122243/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [86, 9, 61], ⟨247, true, (63053/200000)⟩⟩, ⟨.polynomial 33, [87, 41, 28], ⟨269, false, (16231/25000)⟩⟩, ⟨.polynomial 34, [11, 80, 54], ⟨269, true, (63053/200000)⟩⟩, ⟨.polynomial 35, [78, 19, 30], ⟨349, true, (367821/1000000)⟩⟩, ⟨.polynomial 36, [17, 67, 61], ⟨145, true, (282413/1000000)⟩⟩, ⟨.polynomial 37, [68, 25, 58], ⟨149, true, (154557/500000)⟩⟩, ⟨.polynomial 38, [5, 56], ⟨47, true, (51311/500000)⟩⟩, ⟨.polynomial 39, [8, 5], ⟨236, true, (134889/1000000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (134889/1000000)⟩, ⟨47, true, (51311/500000)⟩, ⟨149, true, (154557/500000)⟩, ⟨145, true, (282413/1000000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨269, true, (63053/200000)⟩, ⟨269, false, (16231/25000)⟩, ⟨247, true, (63053/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [3], ⟨134, false, (717587/1000000)⟩⟩, ⟨.polynomial 41, [86], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [60, 96, 110, 27, 59, 56], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [61, 97, 111, 28, 41, 51], ⟨269, false, (499/800)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [62, 98, 112, 29, 14, 95], ⟨469, true, (135293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [62, 95, 109, 25, 63, 55], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [62, 89, 114, 32, 109, 33, 77], ⟨167, true, (10027/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [62, 83, 108, 26, 18, 92, 80], ⟨457, true, (13499/100000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (13499/100000)⟩, ⟨167, true, (10027/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (135293/1000000)⟩, ⟨269, false, (499/800)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (717587/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨457, true, (13499/100000)⟩, ⟨167, true, (10027/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (135293/1000000)⟩, ⟨269, false, (499/800)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (717587/1000000)⟩, ⟨236, true, (134889/1000000)⟩, ⟨47, true, (51311/500000)⟩, ⟨149, true, (154557/500000)⟩, ⟨145, true, (282413/1000000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨269, true, (63053/200000)⟩, ⟨247, true, (63053/200000)⟩, ⟨245, true, (308243/1000000)⟩, ⟨239, true, (369199/1000000)⟩, ⟨34, true, (163907/500000)⟩, ⟨25, true, (79967/250000)⟩, ⟨24, true, (328309/1000000)⟩, ⟨357, true, (135069/1000000)⟩, ⟨267, true, (25853/200000)⟩, ⟨237, true, (183199/1000000)⟩, ⟨369, true, (71839/500000)⟩, ⟨137, true, (9833/62500)⟩, ⟨129, true, (56087/500000)⟩, ⟨14, true, (60707/500000)⟩, ⟨248, true, (28523/250000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (204763628591/250000000000)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (746767/1000000)⟩, ⟨234, false, (160352531143/250000000000)⟩, ⟨49, false, (209350740391/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832953022787/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 24, 25, 26, 32, 35, 37, 39, 41, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 70, 72, 73, 74, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 102, 103, 106, 110, 112, 113, 114, 116, 118, 119, 120, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [42, 0, 74, 9, 73, 10, 47], ⟨179, true, (7633/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [40, 57, 67, 23, 70, 13], ⟨479, true, (26447/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 53, 23, 72, 69, 56, 48], ⟨569, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 6, 16, 73, 83, 29, 76], ⟨16, true, (12907/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 2, 70, 18, 84, 30, 77], ⟨17, true, (3841/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [38, 60, 64, 68, 86, 24, 23], ⟨26, true, (169463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [39, 61, 65, 69, 28, 20, 74], ⟨267, true, (72347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [40, 62, 66, 70, 23, 76, 74], ⟨269, true, (18129/50000)⟩⟩]
def state6 : List Endpoint := [⟨269, true, (18129/50000)⟩, ⟨267, true, (72347/500000)⟩, ⟨26, true, (169463/1000000)⟩, ⟨17, true, (3841/40000)⟩, ⟨16, true, (12907/125000)⟩, ⟨569, true, (60987/500000)⟩, ⟨479, true, (26447/200000)⟩, ⟨179, true, (7633/62500)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [41, 63, 67, 71, 64, 6, 54], ⟨679, true, (99491/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [40, 8, 65, 33, 74, 20, 63], ⟨457, true, (151451/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [41, 9, 66, 34, 69, 59, 7], ⟨567, true, (4987/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 59, 63, 1, 30, 29, 91], ⟨27, true, (167873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 60, 64, 2, 29, 91, 90], ⟨37, true, (1527/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 61, 65, 3, 90, 88, 9], ⟨67, true, (125837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [43, 13, 12, 66, 43], ⟨479, false, (358943/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [43, 60, 18, 65, 77, 72, 71], ⟨367, true, (23649/200000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (23649/200000)⟩, ⟨479, false, (358943/1000000)⟩, ⟨67, true, (125837/1000000)⟩, ⟨37, true, (1527/8000)⟩, ⟨27, true, (167873/1000000)⟩, ⟨567, true, (4987/40000)⟩, ⟨457, true, (151451/1000000)⟩, ⟨679, true, (99491/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [32, 52], ⟨234, true, (29833/250000)⟩⟩, ⟨.polynomial 43, [11, 94, 87], ⟨24, true, (355463/1000000)⟩⟩, ⟨.polynomial 44, [6, 92, 86], ⟨25, true, (353873/1000000)⟩⟩, ⟨.polynomial 45, [93, 5, 8], ⟨56, true, (42939/125000)⟩⟩, ⟨.polynomial 46, [90, 13, 71], ⟨247, true, (165347/500000)⟩⟩, ⟨.polynomial 47, [84, 5, 72], ⟨347, true, (60849/200000)⟩⟩, ⟨.polynomial 48, [85, 45, 25], ⟨349, true, (371971/1000000)⟩⟩, ⟨.polynomial 49, [47, 79, 22], ⟨139, true, (46557/125000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (46557/125000)⟩, ⟨349, true, (371971/1000000)⟩, ⟨347, true, (60849/200000)⟩, ⟨247, true, (165347/500000)⟩, ⟨56, true, (42939/125000)⟩, ⟨25, true, (353873/1000000)⟩, ⟨24, true, (355463/1000000)⟩, ⟨234, true, (29833/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [14, 76, 72], ⟨145, true, (337451/1000000)⟩⟩, ⟨.polynomial 0, [77, 23, 24], ⟨149, true, (347363/1000000)⟩⟩, ⟨.polynomial 51, [76, 29, 71], ⟨489, true, (321293/1000000)⟩⟩, ⟨.polynomial 52, [75, 16, 28], ⟨156, true, (63589/200000)⟩⟩, ⟨.polynomial 1, [10, 53, 108, 97, 65], ⟨29, true, (60783/500000)⟩⟩, ⟨.polynomial 2, [12, 96, 45, 44, 65], ⟨235, true, (168421/1000000)⟩⟩, ⟨.polynomial 3, [102, 99, 46, 57, 64], ⟨234, true, (7633/62500)⟩⟩, ⟨.polynomial 53, [103, 8, 47, 92, 71], ⟨389, true, (13433/125000)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (13433/125000)⟩, ⟨234, true, (7633/62500)⟩, ⟨235, true, (168421/1000000)⟩, ⟨29, true, (60783/500000)⟩, ⟨156, true, (63589/200000)⟩, ⟨489, true, (321293/1000000)⟩, ⟨149, true, (347363/1000000)⟩, ⟨145, true, (337451/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [1, 5, 101, 93, 64], ⟨248, true, (31677/250000)⟩⟩, ⟨.polynomial 8, [113, 7, 106, 104, 68], ⟨14, true, (133189/1000000)⟩⟩, ⟨.polynomial 10, [5, 8, 107, 103, 75], ⟨129, true, (51/400)⟩⟩, ⟨.polynomial 54, [51, 89, 102, 12, 71], ⟨359, true, (79069/500000)⟩⟩, ⟨.polynomial 55, [107, 110, 88, 17, 15, 112, 78], ⟨127, true, (5987/40000)⟩⟩, ⟨.polynomial 12, [101, 111, 89, 116, 15, 113, 79], ⟨137, true, (160731/1000000)⟩⟩, ⟨.polynomial 56, [85, 25, 14, 112, 2, 33, 44], ⟨79, true, (93723/1000000)⟩⟩, ⟨.polynomial 13, [118, 109, 98, 21, 19, 8, 77], ⟨36, true, (171027/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (171027/1000000)⟩, ⟨79, true, (93723/1000000)⟩, ⟨137, true, (160731/1000000)⟩, ⟨127, true, (5987/40000)⟩, ⟨359, true, (79069/500000)⟩, ⟨129, true, (51/400)⟩, ⟨14, true, (133189/1000000)⟩, ⟨248, true, (31677/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨36, true, (171027/1000000)⟩, ⟨79, true, (93723/1000000)⟩, ⟨137, true, (160731/1000000)⟩, ⟨127, true, (5987/40000)⟩, ⟨129, true, (51/400)⟩, ⟨14, true, (133189/1000000)⟩, ⟨248, true, (31677/250000)⟩, ⟨389, true, (13433/125000)⟩, ⟨234, true, (7633/62500)⟩, ⟨235, true, (168421/1000000)⟩, ⟨29, true, (60783/500000)⟩, ⟨156, true, (63589/200000)⟩, ⟨145, true, (337451/1000000)⟩, ⟨347, true, (60849/200000)⟩, ⟨56, true, (42939/125000)⟩, ⟨25, true, (353873/1000000)⟩, ⟨24, true, (355463/1000000)⟩, ⟨479, false, (358943/1000000)⟩, ⟨67, true, (125837/1000000)⟩, ⟨37, true, (1527/8000)⟩, ⟨457, true, (151451/1000000)⟩, ⟨679, true, (99491/1000000)⟩, ⟨269, true, (18129/50000)⟩, ⟨26, true, (169463/1000000)⟩, ⟨17, true, (3841/40000)⟩, ⟨569, true, (60987/500000)⟩, ⟨179, true, (7633/62500)⟩, ⟨269, false, (499/800)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (717587/1000000)⟩, ⟨236, true, (134889/1000000)⟩, ⟨245, true, (308243/1000000)⟩, ⟨239, true, (369199/1000000)⟩, ⟨357, true, (135069/1000000)⟩, ⟨237, true, (183199/1000000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (204763628591/250000000000)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (160352531143/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832953022787/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 20, 21, 22, 25, 26, 27, 30, 31, 32, 34, 35, 37, 39, 44, 45, 46, 47, 48, 55, 56, 60, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [5, 34, 57, 81, 24, 68, 29], ⟨47, true, (60873/500000)⟩⟩, ⟨.polynomial 15, [60, 32, 71, 67, 73, 64, 47], ⟨369, true, (37331/250000)⟩⟩, ⟨.polynomial 16, [34, 63, 61, 37, 72, 15, 46], ⟨357, true, (1869/12500)⟩⟩, ⟨.polynomial 58, [12, 61, 66, 77, 34, 15, 33], ⟨256, true, (7023/50000)⟩⟩, ⟨.polynomial 21, [65, 78, 73, 71, 37, 61, 41], ⟨237, true, (49453/250000)⟩⟩, ⟨.polynomial 22, [26, 79, 74, 63, 27, 62, 42], ⟨267, true, (147621/1000000)⟩⟩, ⟨.polynomial 59, [14, 58, 74, 75, 38, 67, 23], ⟨235, true, (183793/1000000)⟩⟩, ⟨.polynomial 60, [75, 33, 19, 68, 74, 59, 36], ⟨479, true, (5829/40000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (5829/40000)⟩, ⟨235, true, (183793/1000000)⟩, ⟨267, true, (147621/1000000)⟩, ⟨237, true, (49453/250000)⟩, ⟨256, true, (7023/50000)⟩, ⟨357, true, (1869/12500)⟩, ⟨369, true, (37331/250000)⟩, ⟨47, true, (60873/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [8, 87, 74], ⟨34, true, (357027/1000000)⟩⟩, ⟨.polynomial 61, [28, 10, 70], ⟨39, true, (188799/500000)⟩⟩, ⟨.polynomial 28, [9, 87, 30], ⟨45, true, (366197/1000000)⟩⟩, ⟨.polynomial 29, [10, 12, 3], ⟨49, true, (180597/500000)⟩⟩, ⟨.polynomial 30, [7, 81, 73], ⟨239, true, (95953/250000)⟩⟩, ⟨.polynomial 31, [86, 9, 73], ⟨245, true, (16323/50000)⟩⟩, ⟨.polynomial 32, [87, 8, 70], ⟨247, true, (333621/1000000)⟩⟩, ⟨.polynomial 37, [72, 7, 41], ⟨149, true, (360853/1000000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (360853/1000000)⟩, ⟨247, true, (333621/1000000)⟩, ⟨245, true, (16323/50000)⟩, ⟨239, true, (95953/250000)⟩, ⟨49, true, (180597/500000)⟩, ⟨45, true, (366197/1000000)⟩, ⟨39, true, (188799/500000)⟩, ⟨34, true, (357027/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [3, 55], ⟨123, true, (24987/200000)⟩⟩, ⟨.polynomial 39, [4, 44], ⟨236, true, (149791/1000000)⟩⟩, ⟨.polynomial 40, [30], ⟨134, false, (662549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [69, 92, 98, 42, 29, 63], ⟨269, false, (124313/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [70, 93, 99, 43, 100, 3, 1], ⟨136, false, (18183/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [71, 94, 100, 44, 10, 7], ⟨456, true, (46679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [72, 95, 101, 45, 10, 94], ⟨469, true, (142221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [73, 96, 102, 46, 47, 26, 80], ⟨167, true, (50523/500000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (50523/500000)⟩, ⟨469, true, (142221/1000000)⟩, ⟨456, true, (46679/500000)⟩, ⟨136, false, (18183/40000)⟩, ⟨269, false, (124313/200000)⟩, ⟨134, false, (662549/1000000)⟩, ⟨236, true, (149791/1000000)⟩, ⟨123, true, (24987/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [73, 85, 25, 43, 38, 87, 49], ⟨567, true, (127609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 45, 102, 24, 101, 9, 78], ⟨179, true, (129101/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [54, 1, 44, 103, 74, 105], ⟨47, false, (210269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 4, 49, 100, 109, 32, 103], ⟨16, true, (27421/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 5, 50, 101, 103, 93, 35], ⟨368, true, (4727/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 21, 98, 14, 111, 34, 105], ⟨17, true, (97279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 22, 99, 15, 105, 95, 37], ⟨378, true, (3941/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [72, 9, 94, 97, 114, 47, 46], ⟨26, true, (179581/1000000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (179581/1000000)⟩, ⟨378, true, (3941/40000)⟩, ⟨17, true, (97279/1000000)⟩, ⟨368, true, (4727/50000)⟩, ⟨16, true, (27421/250000)⟩, ⟨47, false, (210269/500000)⟩, ⟨179, true, (129101/1000000)⟩, ⟨567, true, (127609/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨26, true, (179581/1000000)⟩, ⟨378, true, (3941/40000)⟩, ⟨17, true, (97279/1000000)⟩, ⟨368, true, (4727/50000)⟩, ⟨16, true, (27421/250000)⟩, ⟨47, false, (210269/500000)⟩, ⟨179, true, (129101/1000000)⟩, ⟨167, true, (50523/500000)⟩, ⟨469, true, (142221/1000000)⟩, ⟨456, true, (46679/500000)⟩, ⟨136, false, (18183/40000)⟩, ⟨269, false, (124313/200000)⟩, ⟨134, false, (662549/1000000)⟩, ⟨236, true, (149791/1000000)⟩, ⟨247, true, (333621/1000000)⟩, ⟨239, true, (95953/250000)⟩, ⟨39, true, (188799/500000)⟩, ⟨34, true, (357027/1000000)⟩, ⟨479, true, (5829/40000)⟩, ⟨235, true, (183793/1000000)⟩, ⟨237, true, (49453/250000)⟩, ⟨256, true, (7023/50000)⟩, ⟨357, true, (1869/12500)⟩, ⟨369, true, (37331/250000)⟩, ⟨47, true, (60873/500000)⟩, ⟨137, true, (160731/1000000)⟩, ⟨129, true, (51/400)⟩, ⟨248, true, (31677/250000)⟩, ⟨156, true, (63589/200000)⟩, ⟨145, true, (337451/1000000)⟩, ⟨347, true, (60849/200000)⟩, ⟨56, true, (42939/125000)⟩, ⟨25, true, (353873/1000000)⟩, ⟨24, true, (355463/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (204763628591/250000000000)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (160352531143/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 36, 38, 43, 44, 45, 46, 47, 48, 57, 60, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [42, 9, 62, 65, 20, 14, 70], ⟨267, true, (30043/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [43, 10, 63, 66, 16, 72, 70], ⟨269, true, (45633/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [42, 8, 62, 27, 69, 31, 61], ⟨457, true, (40187/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [43, 9, 63, 28, 65, 31, 37], ⟨567, true, (130067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 58, 61, 1, 37, 36, 85], ⟨27, true, (8889/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 59, 62, 2, 83, 36, 9], ⟨67, true, (69127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 60, 63, 3, 48, 18], ⟨347, false, (538949/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 13, 25, 64, 24, 86, 23], ⟨37, true, (198481/1000000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (198481/1000000)⟩, ⟨347, false, (538949/1000000)⟩, ⟨67, true, (69127/500000)⟩, ⟨27, true, (8889/50000)⟩, ⟨567, true, (130067/1000000)⟩, ⟨457, true, (40187/250000)⟩, ⟨269, true, (45633/125000)⟩, ⟨267, true, (30043/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [46, 14, 26, 65, 46], ⟨479, false, (35197/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [46, 60, 17, 64, 39, 10, 69], ⟨367, true, (61409/500000)⟩⟩, ⟨.polynomial 43, [10, 88, 82], ⟨24, true, (365581/1000000)⟩⟩, ⟨.polynomial 44, [6, 87, 81], ⟨25, true, (18189/50000)⟩⟩, ⟨.polynomial 63, [36, 88, 9], ⟨45, true, (187747/500000)⟩⟩, ⟨.polynomial 45, [89, 7, 9], ⟨56, true, (361321/1000000)⟩⟩, ⟨.polynomial 64, [86, 35, 23], ⟨245, true, (163409/500000)⟩⟩, ⟨.polynomial 46, [87, 14, 71], ⟨247, true, (67243/200000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (67243/200000)⟩, ⟨245, true, (163409/500000)⟩, ⟨56, true, (361321/1000000)⟩, ⟨45, true, (187747/500000)⟩, ⟨25, true, (18189/50000)⟩, ⟨24, true, (365581/1000000)⟩, ⟨367, true, (61409/500000)⟩, ⟨479, false, (35197/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 65, [81, 78, 25], ⟨345, true, (139679/500000)⟩⟩, ⟨.polynomial 47, [82, 7, 73], ⟨347, true, (154409/500000)⟩⟩, ⟨.polynomial 48, [83, 41, 26], ⟨349, true, (76909/200000)⟩⟩, ⟨.polynomial 49, [44, 79, 25], ⟨139, true, (23927/62500)⟩⟩, ⟨.polynomial 50, [17, 77, 74], ⟨145, true, (86687/250000)⟩⟩, ⟨.polynomial 0, [78, 39, 27], ⟨149, true, (183913/500000)⟩⟩, ⟨.polynomial 51, [77, 30, 73], ⟨489, true, (328221/1000000)⟩⟩, ⟨.polynomial 52, [77, 19, 30], ⟨156, true, (324113/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (324113/1000000)⟩, ⟨489, true, (328221/1000000)⟩, ⟨149, true, (183913/500000)⟩, ⟨145, true, (86687/250000)⟩, ⟨139, true, (23927/62500)⟩, ⟨349, true, (76909/200000)⟩, ⟨347, true, (154409/500000)⟩, ⟨345, true, (139679/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 1, [13, 50, 105, 95, 70], ⟨29, true, (129411/1000000)⟩⟩, ⟨.polynomial 3, [99, 96, 40, 52, 68], ⟨234, true, (129581/1000000)⟩⟩, ⟨.polynomial 53, [100, 7, 41, 90, 74], ⟨389, true, (55703/500000)⟩⟩, ⟨.polynomial 66, [90, 30, 89, 88, 37], ⟨358, true, (110091/1000000)⟩⟩, ⟨.polynomial 67, [15, 100, 106, 13, 78], ⟨456, true, (94659/1000000)⟩⟩, ⟨.polynomial 6, [3, 6, 100, 93, 70], ⟨248, true, (130727/1000000)⟩⟩, ⟨.polynomial 8, [111, 8, 105, 103, 74], ⟨14, true, (136713/1000000)⟩⟩, ⟨.polynomial 54, [46, 90, 100, 12, 76], ⟨359, true, (163711/1000000)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (163711/1000000)⟩, ⟨14, true, (136713/1000000)⟩, ⟨248, true, (130727/1000000)⟩, ⟨456, true, (94659/1000000)⟩, ⟨358, true, (110091/1000000)⟩, ⟨389, true, (55703/500000)⟩, ⟨234, true, (129581/1000000)⟩, ⟨29, true, (129411/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [105, 108, 89, 20, 16, 109, 81], ⟨127, true, (75877/500000)⟩⟩, ⟨.polynomial 12, [99, 109, 90, 113, 15, 110, 82], ⟨137, true, (161347/1000000)⟩⟩, ⟨.polynomial 56, [87, 26, 14, 110, 2, 36, 70], ⟨79, true, (9707/100000)⟩⟩, ⟨.polynomial 57, [4, 57, 92, 115, 37, 18, 71], ⟨47, true, (1571/12500)⟩⟩, ⟨.polynomial 68, [25, 98, 23, 49, 24, 101, 83], ⟨36, true, (8991/50000)⟩⟩, ⟨.polynomial 15, [96, 50, 106, 102, 108, 99, 84], ⟨369, true, (37833/250000)⟩⟩, ⟨.polynomial 16, [23, 98, 97, 58, 107, 20, 83], ⟨357, true, (30903/200000)⟩⟩, ⟨.polynomial 58, [58, 97, 101, 112, 52, 18, 51], ⟨256, true, (81989/500000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (81989/500000)⟩, ⟨357, true, (30903/200000)⟩, ⟨369, true, (37833/250000)⟩, ⟨36, true, (8991/50000)⟩, ⟨47, true, (1571/12500)⟩, ⟨79, true, (9707/100000)⟩, ⟨137, true, (161347/1000000)⟩, ⟨127, true, (75877/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨256, true, (81989/500000)⟩, ⟨357, true, (30903/200000)⟩, ⟨369, true, (37833/250000)⟩, ⟨36, true, (8991/50000)⟩, ⟨47, true, (1571/12500)⟩, ⟨79, true, (9707/100000)⟩, ⟨137, true, (161347/1000000)⟩, ⟨127, true, (75877/500000)⟩, ⟨14, true, (136713/1000000)⟩, ⟨248, true, (130727/1000000)⟩, ⟨456, true, (94659/1000000)⟩, ⟨358, true, (110091/1000000)⟩, ⟨389, true, (55703/500000)⟩, ⟨234, true, (129581/1000000)⟩, ⟨29, true, (129411/1000000)⟩, ⟨156, true, (324113/1000000)⟩, ⟨145, true, (86687/250000)⟩, ⟨347, true, (154409/500000)⟩, ⟨345, true, (139679/500000)⟩, ⟨247, true, (67243/200000)⟩, ⟨56, true, (361321/1000000)⟩, ⟨25, true, (18189/50000)⟩, ⟨24, true, (365581/1000000)⟩, ⟨479, false, (35197/100000)⟩, ⟨37, true, (198481/1000000)⟩, ⟨347, false, (538949/1000000)⟩, ⟨67, true, (69127/500000)⟩, ⟨567, true, (130067/1000000)⟩, ⟨457, true, (40187/250000)⟩, ⟨269, true, (45633/125000)⟩, ⟨26, true, (179581/1000000)⟩, ⟨17, true, (97279/1000000)⟩, ⟨47, false, (210269/500000)⟩, ⟨179, true, (129101/1000000)⟩, ⟨269, false, (124313/200000)⟩, ⟨239, true, (95953/250000)⟩, ⟨479, true, (5829/40000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 24, 26, 28, 29, 31, 32, 33, 34, 36, 37, 38, 40, 42, 45, 46, 51, 55, 58, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [61, 73, 68, 67, 35, 58, 41], ⟨237, true, (200179/1000000)⟩⟩, ⟨.polynomial 69, [82, 37, 76, 20, 15, 59, 33], ⟨129, true, (135197/1000000)⟩⟩, ⟨.polynomial 60, [20, 35, 18, 63, 69, 55, 41], ⟨479, true, (149687/1000000)⟩⟩, ⟨.polynomial 27, [6, 81, 69], ⟨34, true, (18291/50000)⟩⟩, ⟨.polynomial 61, [28, 9, 65], ⟨39, true, (388551/1000000)⟩⟩, ⟨.polynomial 28, [9, 81, 33], ⟨45, true, (94857/250000)⟩⟩, ⟨.polynomial 29, [10, 11, 3], ⟨49, true, (372437/1000000)⟩⟩, ⟨.polynomial 30, [6, 75, 68], ⟨239, true, (386179/1000000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (386179/1000000)⟩, ⟨49, true, (372437/1000000)⟩, ⟨45, true, (94857/250000)⟩, ⟨39, true, (388551/1000000)⟩, ⟨34, true, (18291/50000)⟩, ⟨479, true, (149687/1000000)⟩, ⟨129, true, (135197/1000000)⟩, ⟨237, true, (200179/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [80, 8, 18], ⟨245, true, (351637/1000000)⟩⟩, ⟨.polynomial 70, [75, 72, 19], ⟨345, true, (280659/1000000)⟩⟩, ⟨.polynomial 71, [35, 71, 33], ⟨349, false, (797919/1000000)⟩⟩, ⟨.polynomial 37, [69, 8, 44], ⟨149, true, (92947/250000)⟩⟩, ⟨.polynomial 39, [4, 46], ⟨236, true, (7577/50000)⟩⟩, ⟨.polynomial 72, [26], ⟨123, true, (129581/1000000)⟩⟩, ⟨.polynomial 40, [30], ⟨134, false, (163313/250000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (719341/1000000)⟩⟩]
def state21 : List Endpoint := [⟨135, false, (719341/1000000)⟩, ⟨134, false, (163313/250000)⟩, ⟨123, true, (129581/1000000)⟩, ⟨236, true, (7577/50000)⟩, ⟨149, true, (92947/250000)⟩, ⟨349, false, (797919/1000000)⟩, ⟨345, true, (280659/1000000)⟩, ⟨245, true, (351637/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [67, 88, 94, 46, 30, 63], ⟨269, false, (620507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 89, 95, 47, 96, 3, 2], ⟨136, false, (223579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [69, 90, 96, 48, 12, 9], ⟨456, true, (49267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [70, 91, 97, 49, 12, 90], ⟨469, true, (143737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [71, 92, 98, 50, 51, 27, 78], ⟨167, true, (20299/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 49, 97, 25, 96, 9, 75], ⟨179, true, (5223/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [60, 49, 48, 98, 72, 100], ⟨47, false, (417697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [72, 4, 23, 95, 97, 88, 34], ⟨368, true, (95303/1000000)⟩⟩]
def state22 : List Endpoint := [⟨368, true, (95303/1000000)⟩, ⟨47, false, (417697/1000000)⟩, ⟨179, true, (5223/40000)⟩, ⟨167, true, (20299/200000)⟩, ⟨469, true, (143737/1000000)⟩, ⟨456, true, (49267/500000)⟩, ⟨136, false, (223579/500000)⟩, ⟨269, false, (620507/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 4, 53, 96, 105, 32, 99], ⟨16, true, (111271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 22, 93, 44, 106, 33, 100], ⟨17, true, (48827/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 23, 94, 45, 100, 91, 38], ⟨378, true, (20017/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [71, 8, 90, 93, 109, 49, 48], ⟨26, true, (91447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 9, 91, 94, 27, 47, 98], ⟨267, true, (19003/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [73, 10, 92, 95, 21, 100, 98], ⟨269, true, (91611/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [73, 8, 91, 36, 20, 46, 90], ⟨457, true, (162713/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [74, 9, 92, 37, 94, 46, 68], ⟨567, true, (5237/40000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (5237/40000)⟩, ⟨457, true, (162713/1000000)⟩, ⟨269, true, (91611/250000)⟩, ⟨267, true, (19003/125000)⟩, ⟨26, true, (91447/500000)⟩, ⟨378, true, (20017/200000)⟩, ⟨17, true, (48827/500000)⟩, ⟨16, true, (111271/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨567, true, (5237/40000)⟩, ⟨457, true, (162713/1000000)⟩, ⟨269, true, (91611/250000)⟩, ⟨267, true, (19003/125000)⟩, ⟨26, true, (91447/500000)⟩, ⟨378, true, (20017/200000)⟩, ⟨17, true, (48827/500000)⟩, ⟨16, true, (111271/1000000)⟩, ⟨368, true, (95303/1000000)⟩, ⟨47, false, (417697/1000000)⟩, ⟨179, true, (5223/40000)⟩, ⟨167, true, (20299/200000)⟩, ⟨469, true, (143737/1000000)⟩, ⟨456, true, (49267/500000)⟩, ⟨136, false, (223579/500000)⟩, ⟨269, false, (620507/1000000)⟩, ⟨135, false, (719341/1000000)⟩, ⟨134, false, (163313/250000)⟩, ⟨236, true, (7577/50000)⟩, ⟨349, false, (797919/1000000)⟩, ⟨239, true, (386179/1000000)⟩, ⟨39, true, (388551/1000000)⟩, ⟨34, true, (18291/50000)⟩, ⟨479, true, (149687/1000000)⟩, ⟨129, true, (135197/1000000)⟩, ⟨237, true, (200179/1000000)⟩, ⟨256, true, (81989/500000)⟩, ⟨357, true, (30903/200000)⟩, ⟨369, true, (37833/250000)⟩, ⟨47, true, (1571/12500)⟩, ⟨137, true, (161347/1000000)⟩, ⟨248, true, (130727/1000000)⟩, ⟨234, true, (129581/1000000)⟩, ⟨347, true, (154409/500000)⟩, ⟨56, true, (361321/1000000)⟩, ⟨25, true, (18189/50000)⟩, ⟨24, true, (365581/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 41, 45, 49, 52, 53, 54, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 54, 57, 1, 36, 35, 80], ⟨27, true, (5657/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 55, 58, 2, 78, 35, 8], ⟨67, true, (70823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 56, 59, 3, 45, 19], ⟨347, false, (66583/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [43, 13, 26, 60, 25, 81, 24], ⟨37, true, (202933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [44, 14, 27, 61, 44], ⟨479, false, (10953/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [44, 56, 17, 60, 38, 10, 65], ⟨367, true, (61889/500000)⟩⟩, ⟨.polynomial 43, [10, 83, 77], ⟨24, true, (184447/500000)⟩⟩, ⟨.polynomial 44, [6, 82, 76], ⟨25, true, (22939/62500)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (22939/62500)⟩, ⟨24, true, (184447/500000)⟩, ⟨367, true, (61889/500000)⟩, ⟨479, false, (10953/31250)⟩, ⟨37, true, (202933/1000000)⟩, ⟨347, false, (66583/125000)⟩, ⟨67, true, (70823/500000)⟩, ⟨27, true, (5657/31250)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [37, 83, 9], ⟨45, true, (381393/1000000)⟩⟩, ⟨.polynomial 45, [84, 7, 9], ⟨56, true, (365571/1000000)⟩⟩, ⟨.polynomial 64, [81, 36, 23], ⟨245, true, (44439/125000)⟩⟩, ⟨.polynomial 46, [82, 14, 67], ⟨247, true, (42253/125000)⟩⟩, ⟨.polynomial 65, [77, 74, 25], ⟨345, true, (142267/500000)⟩⟩, ⟨.polynomial 47, [78, 7, 69], ⟨347, true, (154889/500000)⟩⟩, ⟨.polynomial 48, [79, 42, 26], ⟨349, true, (388069/1000000)⟩⟩, ⟨.polynomial 49, [45, 75, 25], ⟨139, true, (192461/500000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (192461/500000)⟩, ⟨349, true, (388069/1000000)⟩, ⟨347, true, (154889/500000)⟩, ⟨345, true, (142267/500000)⟩, ⟨247, true, (42253/125000)⟩, ⟨245, true, (44439/125000)⟩, ⟨56, true, (365571/1000000)⟩, ⟨45, true, (381393/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 50, [17, 73, 70], ⟨145, true, (348713/1000000)⟩⟩, ⟨.polynomial 0, [74, 40, 27], ⟨149, true, (186631/500000)⟩⟩, ⟨.polynomial 51, [73, 30, 69], ⟨489, true, (329737/1000000)⟩⟩, ⟨.polynomial 52, [73, 19, 30], ⟨156, true, (16271/50000)⟩⟩, ⟨.polynomial 1, [13, 44, 100, 90, 67], ⟨29, true, (133209/1000000)⟩⟩, ⟨.polynomial 2, [53, 89, 41, 10, 67], ⟨235, true, (198589/1000000)⟩⟩, ⟨.polynomial 3, [95, 92, 42, 53, 66], ⟨234, true, (131701/1000000)⟩⟩, ⟨.polynomial 66, [86, 31, 85, 84, 37], ⟨358, true, (14083/125000)⟩⟩]
def state26 : List Endpoint := [⟨358, true, (14083/125000)⟩, ⟨234, true, (131701/1000000)⟩, ⟨235, true, (198589/1000000)⟩, ⟨29, true, (133209/1000000)⟩, ⟨156, true, (16271/50000)⟩, ⟨489, true, (329737/1000000)⟩, ⟨149, true, (186631/500000)⟩, ⟨145, true, (348713/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 73, [85, 52, 8, 32, 38], ⟨389, true, (14189/125000)⟩⟩, ⟨.polynomial 67, [16, 96, 102, 14, 75], ⟨456, true, (99321/1000000)⟩⟩, ⟨.polynomial 6, [3, 7, 96, 90, 45], ⟨248, true, (8457/62500)⟩⟩, ⟨.polynomial 8, [107, 9, 101, 99, 72], ⟨14, true, (2753/20000)⟩⟩, ⟨.polynomial 54, [48, 87, 96, 13, 74], ⟨359, true, (5159/31250)⟩⟩, ⟨.polynomial 12, [95, 104, 86, 108, 15, 105, 78], ⟨137, true, (161477/1000000)⟩⟩, ⟨.polynomial 56, [83, 26, 14, 105, 1, 36, 46], ⟨79, true, (24603/250000)⟩⟩, ⟨.polynomial 57, [3, 58, 88, 110, 37, 18, 47], ⟨47, true, (127969/1000000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (127969/1000000)⟩, ⟨79, true, (24603/250000)⟩, ⟨137, true, (161477/1000000)⟩, ⟨359, true, (5159/31250)⟩, ⟨14, true, (2753/20000)⟩, ⟨248, true, (8457/62500)⟩, ⟨456, true, (99321/1000000)⟩, ⟨389, true, (14189/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 68, [25, 94, 23, 50, 24, 97, 80], ⟨36, true, (182951/1000000)⟩⟩, ⟨.polynomial 15, [92, 51, 101, 98, 103, 95, 81], ⟨369, true, (9473/62500)⟩⟩, ⟨.polynomial 16, [23, 94, 93, 59, 102, 20, 80], ⟨357, true, (158129/1000000)⟩⟩, ⟨.polynomial 58, [13, 93, 97, 107, 53, 18, 52], ⟨256, true, (84901/500000)⟩⟩, ⟨.polynomial 21, [96, 108, 103, 102, 56, 93, 76], ⟨237, true, (200563/1000000)⟩⟩, ⟨.polynomial 69, [117, 60, 111, 25, 16, 94, 46], ⟨129, true, (138247/1000000)⟩⟩, ⟨.polynomial 59, [15, 90, 25, 105, 27, 98, 33], ⟨235, true, (102387/500000)⟩⟩, ⟨.polynomial 60, [26, 49, 22, 99, 105, 91, 55], ⟨479, true, (75899/500000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (75899/500000)⟩, ⟨235, true, (102387/500000)⟩, ⟨129, true, (138247/1000000)⟩, ⟨237, true, (200563/1000000)⟩, ⟨256, true, (84901/500000)⟩, ⟨357, true, (158129/1000000)⟩, ⟨369, true, (9473/62500)⟩, ⟨36, true, (182951/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨479, true, (75899/500000)⟩, ⟨235, true, (102387/500000)⟩, ⟨129, true, (138247/1000000)⟩, ⟨237, true, (200563/1000000)⟩, ⟨256, true, (84901/500000)⟩, ⟨357, true, (158129/1000000)⟩, ⟨369, true, (9473/62500)⟩, ⟨36, true, (182951/1000000)⟩, ⟨47, true, (127969/1000000)⟩, ⟨79, true, (24603/250000)⟩, ⟨137, true, (161477/1000000)⟩, ⟨14, true, (2753/20000)⟩, ⟨248, true, (8457/62500)⟩, ⟨456, true, (99321/1000000)⟩, ⟨389, true, (14189/125000)⟩, ⟨358, true, (14083/125000)⟩, ⟨234, true, (131701/1000000)⟩, ⟨29, true, (133209/1000000)⟩, ⟨156, true, (16271/50000)⟩, ⟨145, true, (348713/1000000)⟩, ⟨347, true, (154889/500000)⟩, ⟨247, true, (42253/125000)⟩, ⟨56, true, (365571/1000000)⟩, ⟨25, true, (22939/62500)⟩, ⟨24, true, (184447/500000)⟩, ⟨479, false, (10953/31250)⟩, ⟨37, true, (202933/1000000)⟩, ⟨347, false, (66583/125000)⟩, ⟨67, true, (70823/500000)⟩, ⟨567, true, (5237/40000)⟩, ⟨457, true, (162713/1000000)⟩, ⟨269, true, (91611/250000)⟩, ⟨26, true, (91447/500000)⟩, ⟨179, true, (5223/40000)⟩, ⟨269, false, (620507/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 23, 26, 28, 30, 32, 33, 35, 36, 37, 38, 40, 41, 42, 44, 50, 55, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [7, 75, 63], ⟨34, true, (368951/1000000)⟩⟩, ⟨.polynomial 61, [27, 10, 59], ⟨39, true, (78869/200000)⟩⟩, ⟨.polynomial 28, [10, 75, 32], ⟨45, true, (191841/500000)⟩⟩, ⟨.polynomial 29, [11, 12, 3], ⟨49, true, (378179/1000000)⟩⟩, ⟨.polynomial 30, [7, 69, 62], ⟨239, true, (386563/1000000)⟩⟩, ⟨.polynomial 31, [74, 9, 18], ⟨245, true, (362123/1000000)⟩⟩, ⟨.polynomial 70, [69, 66, 19], ⟨345, true, (285321/1000000)⟩⟩, ⟨.polynomial 71, [34, 65, 32], ⟨349, false, (9877/12500)⟩⟩]
def state29 : List Endpoint := [⟨349, false, (9877/12500)⟩, ⟨345, true, (285321/1000000)⟩, ⟨245, true, (362123/1000000)⟩, ⟨239, true, (386563/1000000)⟩, ⟨49, true, (378179/1000000)⟩, ⟨45, true, (191841/500000)⟩, ⟨39, true, (78869/200000)⟩, ⟨34, true, (368951/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [63, 8, 41], ⟨149, true, (375373/1000000)⟩⟩, ⟨.polynomial 39, [4, 43], ⟨236, true, (15209/100000)⟩⟩, ⟨.polynomial 72, [26], ⟨123, true, (131701/1000000)⟩⟩, ⟨.polynomial 40, [30], ⟨134, false, (651287/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (714679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [61, 82, 88, 45, 30, 57], ⟨269, false, (154999/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 83, 89, 46, 90, 3, 2], ⟨136, false, (445437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [63, 84, 90, 47, 12, 9], ⟨456, true, (100521/1000000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (100521/1000000)⟩, ⟨136, false, (445437/1000000)⟩, ⟨269, false, (154999/250000)⟩, ⟨135, false, (714679/1000000)⟩, ⟨134, false, (651287/1000000)⟩, ⟨123, true, (131701/1000000)⟩, ⟨236, true, (15209/100000)⟩, ⟨149, true, (375373/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [64, 85, 91, 48, 12, 84], ⟨469, true, (144511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 47, 90, 25, 89, 8, 68], ⟨179, true, (65529/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [54, 47, 46, 91, 65, 93], ⟨47, false, (83341/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [65, 3, 23, 88, 90, 81, 34], ⟨368, true, (1913/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 3, 51, 89, 98, 31, 92], ⟨16, true, (111733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [65, 21, 86, 42, 99, 32, 93], ⟨17, true, (48877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 22, 87, 43, 93, 84, 36], ⟨378, true, (50469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [64, 7, 83, 86, 102, 47, 46], ⟨26, true, (91989/500000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (91989/500000)⟩, ⟨378, true, (50469/500000)⟩, ⟨17, true, (48877/500000)⟩, ⟨16, true, (111733/1000000)⟩, ⟨368, true, (1913/20000)⟩, ⟨47, false, (83341/200000)⟩, ⟨179, true, (65529/500000)⟩, ⟨469, true, (144511/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 8, 84, 87, 27, 45, 91], ⟨267, true, (152771/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [65, 7, 83, 35, 18, 44, 82], ⟨457, true, (81997/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [66, 8, 84, 36, 86, 44, 61], ⟨567, true, (65553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [66, 79, 82, 1, 51, 50, 105], ⟨27, true, (182087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 80, 83, 2, 103, 50, 7], ⟨67, true, (35627/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 81, 84, 3, 70, 17], ⟨347, false, (66417/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [68, 12, 30, 85, 29, 106, 28], ⟨37, true, (12801/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [69, 13, 31, 86, 69], ⟨479, false, (350013/1000000)⟩⟩]
def state32 : List Endpoint := [⟨479, false, (350013/1000000)⟩, ⟨37, true, (12801/62500)⟩, ⟨347, false, (66417/125000)⟩, ⟨67, true, (35627/250000)⟩, ⟨27, true, (182087/1000000)⟩, ⟨567, true, (65553/500000)⟩, ⟨457, true, (81997/500000)⟩, ⟨267, true, (152771/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨479, false, (350013/1000000)⟩, ⟨37, true, (12801/62500)⟩, ⟨347, false, (66417/125000)⟩, ⟨67, true, (35627/250000)⟩, ⟨27, true, (182087/1000000)⟩, ⟨567, true, (65553/500000)⟩, ⟨457, true, (81997/500000)⟩, ⟨267, true, (152771/1000000)⟩, ⟨26, true, (91989/500000)⟩, ⟨378, true, (50469/500000)⟩, ⟨17, true, (48877/500000)⟩, ⟨368, true, (1913/20000)⟩, ⟨47, false, (83341/200000)⟩, ⟨179, true, (65529/500000)⟩, ⟨469, true, (144511/1000000)⟩, ⟨456, true, (100521/1000000)⟩, ⟨136, false, (445437/1000000)⟩, ⟨269, false, (154999/250000)⟩, ⟨135, false, (714679/1000000)⟩, ⟨134, false, (651287/1000000)⟩, ⟨236, true, (15209/100000)⟩, ⟨349, false, (9877/12500)⟩, ⟨239, true, (386563/1000000)⟩, ⟨479, true, (75899/500000)⟩, ⟨235, true, (102387/500000)⟩, ⟨129, true, (138247/1000000)⟩, ⟨237, true, (200563/1000000)⟩, ⟨256, true, (84901/500000)⟩, ⟨357, true, (158129/1000000)⟩, ⟨369, true, (9473/62500)⟩, ⟨47, true, (127969/1000000)⟩, ⟨137, true, (161477/1000000)⟩, ⟨248, true, (8457/62500)⟩, ⟨347, true, (154889/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [35, 47, 14, 51, 33, 9, 56], ⟨367, true, (1939/15625)⟩⟩, ⟨.polynomial 43, [9, 74, 68], ⟨24, true, (184989/500000)⟩⟩, ⟨.polynomial 44, [6, 73, 67], ⟨25, true, (368087/1000000)⟩⟩, ⟨.polynomial 63, [33, 74, 9], ⟨45, true, (384963/1000000)⟩⟩, ⟨.polynomial 64, [71, 31, 19], ⟨245, true, (363323/1000000)⟩⟩, ⟨.polynomial 46, [72, 12, 57], ⟨247, true, (338771/1000000)⟩⟩, ⟨.polynomial 65, [67, 64, 21], ⟨345, true, (286521/1000000)⟩⟩, ⟨.polynomial 47, [68, 6, 59], ⟨347, true, (19381/62500)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (19381/62500)⟩, ⟨345, true, (286521/1000000)⟩, ⟨247, true, (338771/1000000)⟩, ⟨245, true, (363323/1000000)⟩, ⟨45, true, (384963/1000000)⟩, ⟨25, true, (368087/1000000)⟩, ⟨24, true, (184989/500000)⟩, ⟨367, true, (1939/15625)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [69, 37, 22], ⟨349, true, (389079/1000000)⟩⟩, ⟨.polynomial 49, [40, 65, 22], ⟨139, true, (77107/200000)⟩⟩, ⟨.polynomial 50, [16, 63, 60], ⟨145, true, (174997/500000)⟩⟩, ⟨.polynomial 0, [64, 34, 24], ⟨149, true, (23491/62500)⟩⟩, ⟨.polynomial 51, [63, 26, 59], ⟨489, true, (330511/1000000)⟩⟩, ⟨.polynomial 1, [11, 38, 89, 79, 56], ⟨29, true, (134693/1000000)⟩⟩, ⟨.polynomial 3, [83, 80, 36, 46, 54], ⟨234, true, (33447/250000)⟩⟩, ⟨.polynomial 66, [74, 26, 73, 72, 31], ⟨358, true, (113441/1000000)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (113441/1000000)⟩, ⟨234, true, (33447/250000)⟩, ⟨29, true, (134693/1000000)⟩, ⟨489, true, (330511/1000000)⟩, ⟨149, true, (23491/62500)⟩, ⟨145, true, (174997/500000)⟩, ⟨139, true, (77107/200000)⟩, ⟨349, true, (389079/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 73, [73, 45, 6, 27, 32], ⟨389, true, (114431/1000000)⟩⟩, ⟨.polynomial 67, [13, 84, 90, 12, 63], ⟨456, true, (20171/200000)⟩⟩, ⟨.polynomial 6, [3, 5, 84, 78, 39], ⟨248, true, (137643/1000000)⟩⟩, ⟨.polynomial 8, [95, 7, 89, 87, 60], ⟨14, true, (8631/62500)⟩⟩, ⟨.polynomial 54, [42, 75, 84, 11, 62], ⟨359, true, (41363/250000)⟩⟩, ⟨.polynomial 12, [83, 92, 74, 96, 13, 93, 66], ⟨137, true, (2019/12500)⟩⟩, ⟨.polynomial 56, [71, 23, 12, 93, 1, 32, 40], ⟨79, true, (99451/1000000)⟩⟩, ⟨.polynomial 57, [3, 51, 76, 98, 33, 16, 41], ⟨47, true, (12991/100000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (12991/100000)⟩, ⟨79, true, (99451/1000000)⟩, ⟨137, true, (2019/12500)⟩, ⟨359, true, (41363/250000)⟩, ⟨14, true, (8631/62500)⟩, ⟨248, true, (137643/1000000)⟩, ⟨456, true, (20171/200000)⟩, ⟨389, true, (114431/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [22, 82, 20, 44, 21, 85, 68], ⟨36, true, (184331/1000000)⟩⟩, ⟨.polynomial 15, [80, 45, 89, 86, 91, 83, 69], ⟨369, true, (75821/500000)⟩⟩, ⟨.polynomial 16, [21, 82, 81, 52, 90, 18, 68], ⟨357, true, (159103/1000000)⟩⟩, ⟨.polynomial 58, [51, 81, 85, 95, 47, 16, 46], ⟨256, true, (10737/62500)⟩⟩, ⟨.polynomial 21, [84, 96, 91, 90, 50, 81, 64], ⟨237, true, (321/1600)⟩⟩, ⟨.polynomial 69, [105, 52, 99, 23, 15, 82, 41], ⟨129, true, (27909/200000)⟩⟩, ⟨.polynomial 59, [15, 78, 23, 93, 25, 86, 30], ⟨235, true, (104107/500000)⟩⟩, ⟨.polynomial 60, [24, 44, 20, 87, 93, 79, 49], ⟨479, true, (153511/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (153511/1000000)⟩, ⟨235, true, (104107/500000)⟩, ⟨129, true, (27909/200000)⟩, ⟨237, true, (321/1600)⟩, ⟨256, true, (10737/62500)⟩, ⟨357, true, (159103/1000000)⟩, ⟨369, true, (75821/500000)⟩, ⟨36, true, (184331/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨479, true, (153511/1000000)⟩, ⟨235, true, (104107/500000)⟩, ⟨129, true, (27909/200000)⟩, ⟨237, true, (321/1600)⟩, ⟨256, true, (10737/62500)⟩, ⟨357, true, (159103/1000000)⟩, ⟨369, true, (75821/500000)⟩, ⟨36, true, (184331/1000000)⟩, ⟨47, true, (12991/100000)⟩, ⟨79, true, (99451/1000000)⟩, ⟨137, true, (2019/12500)⟩, ⟨14, true, (8631/62500)⟩, ⟨248, true, (137643/1000000)⟩, ⟨456, true, (20171/200000)⟩, ⟨389, true, (114431/1000000)⟩, ⟨358, true, (113441/1000000)⟩, ⟨234, true, (33447/250000)⟩, ⟨29, true, (134693/1000000)⟩, ⟨145, true, (174997/500000)⟩, ⟨347, true, (19381/62500)⟩, ⟨247, true, (338771/1000000)⟩, ⟨25, true, (368087/1000000)⟩, ⟨24, true, (184989/500000)⟩, ⟨479, false, (350013/1000000)⟩, ⟨37, true, (12801/62500)⟩, ⟨347, false, (66417/125000)⟩, ⟨67, true, (35627/250000)⟩, ⟨567, true, (65553/500000)⟩, ⟨457, true, (81997/500000)⟩, ⟨26, true, (91989/500000)⟩, ⟨179, true, (65529/500000)⟩, ⟨269, false, (154999/250000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 24, 26, 29, 30, 32, 33, 34, 35, 37, 38, 40, 45, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [7, 71, 59], ⟨34, true, (370331/1000000)⟩⟩, ⟨.polynomial 61, [25, 10, 55], ⟨39, true, (397267/1000000)⟩⟩, ⟨.polynomial 28, [10, 71, 30], ⟨45, true, (48363/125000)⟩⟩, ⟨.polynomial 29, [11, 12, 3], ⟨49, true, (47859/125000)⟩⟩, ⟨.polynomial 30, [7, 65, 58], ⟨239, true, (3093/8000)⟩⟩, ⟨.polynomial 31, [70, 9, 18], ⟨245, true, (365647/1000000)⟩⟩, ⟨.polynomial 70, [65, 62, 19], ⟨345, true, (57371/200000)⟩⟩, ⟨.polynomial 71, [32, 61, 30], ⟨349, false, (788349/1000000)⟩⟩]
def state37 : List Endpoint := [⟨349, false, (788349/1000000)⟩, ⟨345, true, (57371/200000)⟩, ⟨245, true, (365647/1000000)⟩, ⟨239, true, (3093/8000)⟩, ⟨49, true, (47859/125000)⟩, ⟨45, true, (48363/125000)⟩, ⟨39, true, (397267/1000000)⟩, ⟨34, true, (370331/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [59, 8, 38], ⟨149, true, (377569/1000000)⟩⟩, ⟨.polynomial 39, [4, 40], ⟨236, true, (38077/250000)⟩⟩, ⟨.polynomial 72, [26], ⟨123, true, (33447/250000)⟩⟩, ⟨.polynomial 40, [29], ⟨134, false, (325003/500000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (142629/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [57, 78, 84, 42, 30, 53], ⟨269, false, (154949/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [58, 79, 85, 43, 86, 3, 2], ⟨136, false, (22211/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [59, 80, 86, 44, 12, 9], ⟨456, true, (10143/100000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (10143/100000)⟩, ⟨136, false, (22211/50000)⟩, ⟨269, false, (154949/250000)⟩, ⟨135, false, (142629/200000)⟩, ⟨134, false, (325003/500000)⟩, ⟨123, true, (33447/250000)⟩, ⟨236, true, (38077/250000)⟩, ⟨149, true, (377569/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 81, 87, 45, 12, 80], ⟨469, true, (145143/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [60, 45, 86, 25, 85, 8, 64], ⟨179, true, (65677/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [50, 45, 44, 87, 61, 89], ⟨47, false, (26031/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [61, 3, 23, 84, 86, 77, 34], ⟨368, true, (19151/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [60, 20, 81, 40, 94, 31, 88], ⟨17, true, (97801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 21, 82, 41, 88, 79, 35], ⟨378, true, (1583/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [59, 6, 78, 81, 97, 44, 43], ⟨26, true, (92167/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [60, 7, 79, 82, 26, 43, 86], ⟨267, true, (3827/25000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (3827/25000)⟩, ⟨26, true, (92167/500000)⟩, ⟨378, true, (1583/15625)⟩, ⟨17, true, (97801/1000000)⟩, ⟨368, true, (19151/200000)⟩, ⟨47, false, (26031/62500)⟩, ⟨179, true, (65677/500000)⟩, ⟨469, true, (145143/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [60, 6, 78, 34, 17, 42, 77], ⟨457, true, (82271/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [60, 73, 76, 0, 47, 46, 99], ⟨27, true, (36487/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 74, 77, 1, 63, 14], ⟨347, false, (53047/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [61, 9, 27, 78, 26, 99, 25], ⟨37, true, (51437/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [62, 10, 28, 79, 62], ⟨479, false, (349717/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [62, 74, 12, 78, 48, 7, 83], ⟨367, true, (62113/500000)⟩⟩, ⟨.polynomial 43, [7, 101, 95], ⟨24, true, (185167/500000)⟩⟩, ⟨.polynomial 44, [5, 100, 94], ⟨25, true, (73687/200000)⟩⟩]
def state40 : List Endpoint := [⟨25, true, (73687/200000)⟩, ⟨24, true, (185167/500000)⟩, ⟨367, true, (62113/500000)⟩, ⟨479, false, (349717/1000000)⟩, ⟨37, true, (51437/250000)⟩, ⟨347, false, (53047/100000)⟩, ⟨27, true, (36487/200000)⟩, ⟨457, true, (82271/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨25, true, (73687/200000)⟩, ⟨24, true, (185167/500000)⟩, ⟨367, true, (62113/500000)⟩, ⟨479, false, (349717/1000000)⟩, ⟨37, true, (51437/250000)⟩, ⟨347, false, (53047/100000)⟩, ⟨457, true, (82271/500000)⟩, ⟨267, true, (3827/25000)⟩, ⟨26, true, (92167/500000)⟩, ⟨17, true, (97801/1000000)⟩, ⟨368, true, (19151/200000)⟩, ⟨47, false, (26031/62500)⟩, ⟨179, true, (65677/500000)⟩, ⟨469, true, (145143/1000000)⟩, ⟨456, true, (10143/100000)⟩, ⟨136, false, (22211/50000)⟩, ⟨269, false, (154949/250000)⟩, ⟨135, false, (142629/200000)⟩, ⟨134, false, (325003/500000)⟩, ⟨236, true, (38077/250000)⟩, ⟨349, false, (788349/1000000)⟩, ⟨239, true, (3093/8000)⟩, ⟨479, true, (153511/1000000)⟩, ⟨235, true, (104107/500000)⟩, ⟨129, true, (27909/200000)⟩, ⟨237, true, (321/1600)⟩, ⟨256, true, (10737/62500)⟩, ⟨357, true, (159103/1000000)⟩, ⟨369, true, (75821/500000)⟩, ⟨47, true, (12991/100000)⟩, ⟨137, true, (2019/12500)⟩, ⟨248, true, (137643/1000000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [29, 68, 6], ⟨45, true, (96863/250000)⟩⟩, ⟨.polynomial 64, [65, 27, 15], ⟨245, true, (183111/500000)⟩⟩, ⟨.polynomial 46, [66, 9, 51], ⟨247, true, (8477/25000)⟩⟩, ⟨.polynomial 65, [61, 58, 17], ⟨345, true, (28743/100000)⟩⟩, ⟨.polynomial 47, [62, 6, 53], ⟨347, true, (155113/500000)⟩⟩, ⟨.polynomial 48, [63, 33, 18], ⟨349, true, (77957/200000)⟩⟩, ⟨.polynomial 49, [36, 59, 18], ⟨139, true, (192937/500000)⟩⟩, ⟨.polynomial 50, [13, 57, 54], ⟨145, true, (175271/500000)⟩⟩]
def state41 : List Endpoint := [⟨145, true, (175271/500000)⟩, ⟨139, true, (192937/500000)⟩, ⟨349, true, (77957/200000)⟩, ⟨347, true, (155113/500000)⟩, ⟨345, true, (28743/100000)⟩, ⟨247, true, (8477/25000)⟩, ⟨245, true, (183111/500000)⟩, ⟨45, true, (96863/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 0, [58, 30, 20], ⟨149, true, (75573/200000)⟩⟩, ⟨.polynomial 51, [57, 22, 53], ⟨489, true, (331143/1000000)⟩⟩, ⟨.polynomial 1, [11, 34, 83, 73, 50], ⟨29, true, (13531/100000)⟩⟩, ⟨.polynomial 3, [77, 74, 32, 42, 48], ⟨234, true, (134829/1000000)⟩⟩, ⟨.polynomial 66, [68, 22, 67, 66, 27], ⟨358, true, (22771/200000)⟩⟩, ⟨.polynomial 73, [67, 41, 6, 23, 28], ⟨389, true, (4597/40000)⟩⟩, ⟨.polynomial 67, [13, 78, 84, 12, 57], ⟨456, true, (50791/500000)⟩⟩, ⟨.polynomial 6, [3, 5, 78, 72, 35], ⟨248, true, (17313/125000)⟩⟩]
def state42 : List Endpoint := [⟨248, true, (17313/125000)⟩, ⟨456, true, (50791/500000)⟩, ⟨389, true, (4597/40000)⟩, ⟨358, true, (22771/200000)⟩, ⟨234, true, (134829/1000000)⟩, ⟨29, true, (13531/100000)⟩, ⟨489, true, (331143/1000000)⟩, ⟨149, true, (75573/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 8, [89, 7, 83, 81, 54], ⟨14, true, (69221/500000)⟩⟩, ⟨.polynomial 54, [38, 69, 78, 11, 56], ⟨359, true, (41421/250000)⟩⟩, ⟨.polynomial 12, [77, 86, 68, 90, 13, 87, 60], ⟨137, true, (161537/1000000)⟩⟩, ⟨.polynomial 56, [65, 23, 12, 87, 1, 28, 36], ⟨79, true, (49937/500000)⟩⟩, ⟨.polynomial 57, [3, 47, 70, 92, 29, 16, 37], ⟨47, true, (130599/1000000)⟩⟩, ⟨.polynomial 68, [22, 76, 20, 40, 21, 79, 62], ⟨36, true, (185097/1000000)⟩⟩, ⟨.polynomial 15, [74, 41, 83, 80, 85, 77, 63], ⟨369, true, (151671/1000000)⟩⟩, ⟨.polynomial 16, [21, 76, 75, 48, 84, 18, 62], ⟨357, true, (7973/50000)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (7973/50000)⟩, ⟨369, true, (151671/1000000)⟩, ⟨36, true, (185097/1000000)⟩, ⟨47, true, (130599/1000000)⟩, ⟨79, true, (49937/500000)⟩, ⟨137, true, (161537/1000000)⟩, ⟨359, true, (41421/250000)⟩, ⟨14, true, (69221/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 58, [47, 75, 79, 89, 43, 16, 42], ⟨256, true, (43217/250000)⟩⟩, ⟨.polynomial 21, [78, 90, 85, 84, 46, 75, 58], ⟨237, true, (40127/200000)⟩⟩, ⟨.polynomial 69, [99, 48, 93, 23, 15, 76, 37], ⟨129, true, (35051/250000)⟩⟩, ⟨.polynomial 59, [15, 72, 23, 87, 25, 80, 30], ⟨235, true, (2621/12500)⟩⟩, ⟨.polynomial 60, [24, 40, 20, 81, 87, 73, 45], ⟨479, true, (154199/1000000)⟩⟩, ⟨.polynomial 27, [7, 99, 87], ⟨34, true, (371097/1000000)⟩⟩, ⟨.polynomial 61, [34, 10, 83], ⟨39, true, (199311/500000)⟩⟩, ⟨.polynomial 28, [10, 99, 37], ⟨45, true, (388141/1000000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (388141/1000000)⟩, ⟨39, true, (199311/500000)⟩, ⟨34, true, (371097/1000000)⟩, ⟨479, true, (154199/1000000)⟩, ⟨235, true, (2621/12500)⟩, ⟨129, true, (35051/250000)⟩, ⟨237, true, (40127/200000)⟩, ⟨256, true, (43217/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨45, true, (388141/1000000)⟩, ⟨39, true, (199311/500000)⟩, ⟨34, true, (371097/1000000)⟩, ⟨479, true, (154199/1000000)⟩, ⟨235, true, (2621/12500)⟩, ⟨129, true, (35051/250000)⟩, ⟨237, true, (40127/200000)⟩, ⟨256, true, (43217/250000)⟩, ⟨357, true, (7973/50000)⟩, ⟨369, true, (151671/1000000)⟩, ⟨47, true, (130599/1000000)⟩, ⟨79, true, (49937/500000)⟩, ⟨137, true, (161537/1000000)⟩, ⟨14, true, (69221/500000)⟩, ⟨248, true, (17313/125000)⟩, ⟨456, true, (50791/500000)⟩, ⟨389, true, (4597/40000)⟩, ⟨358, true, (22771/200000)⟩, ⟨234, true, (134829/1000000)⟩, ⟨29, true, (13531/100000)⟩, ⟨145, true, (175271/500000)⟩, ⟨347, true, (155113/500000)⟩, ⟨247, true, (8477/25000)⟩, ⟨25, true, (73687/200000)⟩, ⟨24, true, (185167/500000)⟩, ⟨479, false, (349717/1000000)⟩, ⟨347, false, (53047/100000)⟩, ⟨457, true, (82271/500000)⟩, ⟨26, true, (92167/500000)⟩, ⟨179, true, (65677/500000)⟩, ⟨269, false, (154949/250000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 27, 29, 32, 33, 35, 37, 38, 40, 44, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [10, 11, 3], ⟨49, true, (12021/31250)⟩⟩, ⟨.polynomial 30, [7, 60, 53], ⟨239, true, (77327/200000)⟩⟩, ⟨.polynomial 31, [65, 9, 17], ⟨245, true, (7349/20000)⟩⟩, ⟨.polynomial 70, [60, 57, 18], ⟨345, true, (143791/500000)⟩⟩, ⟨.polynomial 71, [30, 56, 29], ⟨349, false, (787187/1000000)⟩⟩, ⟨.polynomial 37, [54, 8, 34], ⟨149, true, (378553/1000000)⟩⟩, ⟨.polynomial 39, [4, 36], ⟨236, true, (152387/1000000)⟩⟩, ⟨.polynomial 72, [25], ⟨123, true, (134829/1000000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (134829/1000000)⟩, ⟨236, true, (152387/1000000)⟩, ⟨149, true, (378553/1000000)⟩, ⟨349, false, (787187/1000000)⟩, ⟨345, true, (143791/500000)⟩, ⟨245, true, (7349/20000)⟩, ⟨239, true, (77327/200000)⟩, ⟨49, true, (12021/31250)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [28], ⟨134, false, (324729/500000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (356209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 73, 79, 38, 29, 48], ⟨269, false, (9683/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 74, 80, 39, 81, 3, 2], ⟨136, false, (2773/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [54, 75, 81, 40, 12, 9], ⟨456, true, (1273/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 76, 82, 41, 12, 75], ⟨469, true, (72693/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 41, 81, 24, 80, 8, 59], ⟨179, true, (131487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [55, 2, 22, 78, 80, 71, 32], ⟨368, true, (9581/100000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (9581/100000)⟩, ⟨179, true, (131487/1000000)⟩, ⟨469, true, (72693/500000)⟩, ⟨456, true, (1273/12500)⟩, ⟨136, false, (2773/6250)⟩, ⟨269, false, (9683/15625)⟩, ⟨135, false, (356209/500000)⟩, ⟨134, false, (324729/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 19, 75, 38, 88, 29, 82], ⟨17, true, (48919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 20, 76, 39, 82, 73, 33], ⟨378, true, (12689/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [53, 5, 72, 75, 91, 42, 41], ⟨26, true, (3689/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [54, 6, 73, 76, 25, 41, 80], ⟨267, true, (153211/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [54, 5, 72, 32, 16, 40, 71], ⟨457, true, (164791/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [54, 67, 70, 0, 45, 44, 93], ⟨27, true, (182549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 68, 71, 1, 57, 13], ⟨347, false, (530099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 8, 26, 72, 25, 93, 24], ⟨37, true, (206207/1000000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (206207/1000000)⟩, ⟨347, false, (530099/1000000)⟩, ⟨27, true, (182549/1000000)⟩, ⟨457, true, (164791/1000000)⟩, ⟨267, true, (153211/1000000)⟩, ⟨26, true, (3689/20000)⟩, ⟨378, true, (12689/125000)⟩, ⟨17, true, (48919/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [56, 9, 27, 73, 56], ⟨479, false, (21849/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [56, 68, 11, 72, 46, 7, 77], ⟨367, true, (124289/1000000)⟩⟩, ⟨.polynomial 43, [7, 95, 89], ⟨24, true, (7409/20000)⟩⟩, ⟨.polynomial 44, [5, 94, 88], ⟨25, true, (368549/1000000)⟩⟩, ⟨.polynomial 63, [38, 95, 7], ⟨45, true, (38839/100000)⟩⟩, ⟨.polynomial 64, [92, 36, 16], ⟨245, true, (91927/250000)⟩⟩, ⟨.polynomial 46, [93, 10, 78], ⟨247, true, (339211/1000000)⟩⟩, ⟨.polynomial 65, [88, 85, 18], ⟨345, true, (1799/6250)⟩⟩]
def state48 : List Endpoint := [⟨345, true, (1799/6250)⟩, ⟨247, true, (339211/1000000)⟩, ⟨245, true, (91927/250000)⟩, ⟨45, true, (38839/100000)⟩, ⟨25, true, (368549/1000000)⟩, ⟨24, true, (7409/20000)⟩, ⟨367, true, (124289/1000000)⟩, ⟨479, false, (21849/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨345, true, (1799/6250)⟩, ⟨247, true, (339211/1000000)⟩, ⟨245, true, (91927/250000)⟩, ⟨45, true, (38839/100000)⟩, ⟨25, true, (368549/1000000)⟩, ⟨24, true, (7409/20000)⟩, ⟨367, true, (124289/1000000)⟩, ⟨479, false, (21849/62500)⟩, ⟨37, true, (206207/1000000)⟩, ⟨347, false, (530099/1000000)⟩, ⟨457, true, (164791/1000000)⟩, ⟨26, true, (3689/20000)⟩, ⟨17, true, (48919/500000)⟩, ⟨368, true, (9581/100000)⟩, ⟨179, true, (131487/1000000)⟩, ⟨469, true, (72693/500000)⟩, ⟨136, false, (2773/6250)⟩, ⟨269, false, (9683/15625)⟩, ⟨135, false, (356209/500000)⟩, ⟨134, false, (324729/500000)⟩, ⟨236, true, (152387/1000000)⟩, ⟨349, false, (787187/1000000)⟩, ⟨239, true, (77327/200000)⟩, ⟨479, true, (154199/1000000)⟩, ⟨235, true, (2621/12500)⟩, ⟨129, true, (35051/250000)⟩, ⟨237, true, (40127/200000)⟩, ⟨357, true, (7973/50000)⟩, ⟨369, true, (151671/1000000)⟩, ⟨137, true, (161537/1000000)⟩, ⟨248, true, (17313/125000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨124, false, (214729/250000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 30, 35, 36, 37, 38, 40, 41, 44, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [57, 6, 48], ⟨347, true, (310289/1000000)⟩⟩, ⟨.polynomial 48, [58, 29, 16], ⟨349, true, (390057/1000000)⟩⟩, ⟨.polynomial 49, [31, 54, 16], ⟨139, true, (48253/125000)⟩⟩, ⟨.polynomial 50, [13, 52, 49], ⟨145, true, (350791/1000000)⟩⟩, ⟨.polynomial 0, [53, 27, 18], ⟨149, true, (189343/500000)⟩⟩, ⟨.polynomial 51, [52, 20, 48], ⟨489, true, (165693/500000)⟩⟩, ⟨.polynomial 1, [11, 31, 78, 68, 45], ⟨29, true, (135613/1000000)⟩⟩, ⟨.polynomial 3, [72, 69, 29, 37, 43], ⟨234, true, (33803/250000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (33803/250000)⟩, ⟨29, true, (135613/1000000)⟩, ⟨489, true, (165693/500000)⟩, ⟨149, true, (189343/500000)⟩, ⟨145, true, (350791/1000000)⟩, ⟨139, true, (48253/125000)⟩, ⟨349, true, (390057/1000000)⟩, ⟨347, true, (310289/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [63, 21, 62, 61, 24], ⟨358, true, (1782/15625)⟩⟩, ⟨.polynomial 73, [62, 37, 6, 22, 25], ⟨389, true, (115151/1000000)⟩⟩, ⟨.polynomial 67, [13, 73, 79, 12, 52], ⟨456, true, (25477/250000)⟩⟩, ⟨.polynomial 6, [3, 5, 73, 67, 32], ⟨248, true, (138911/1000000)⟩⟩, ⟨.polynomial 8, [84, 7, 78, 76, 49], ⟨14, true, (17323/125000)⟩⟩, ⟨.polynomial 54, [35, 64, 73, 11, 51], ⟨359, true, (41443/250000)⟩⟩, ⟨.polynomial 12, [72, 81, 63, 85, 13, 82, 55], ⟨137, true, (80773/500000)⟩⟩, ⟨.polynomial 56, [60, 23, 12, 82, 1, 27, 33], ⟨79, true, (25019/250000)⟩⟩]
def state50 : List Endpoint := [⟨79, true, (25019/250000)⟩, ⟨137, true, (80773/500000)⟩, ⟨359, true, (41443/250000)⟩, ⟨14, true, (17323/125000)⟩, ⟨248, true, (138911/1000000)⟩, ⟨456, true, (25477/250000)⟩, ⟨389, true, (115151/1000000)⟩, ⟨358, true, (1782/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [3, 43, 65, 87, 28, 16, 34], ⟨47, true, (16363/125000)⟩⟩, ⟨.polynomial 68, [22, 71, 20, 37, 21, 74, 57], ⟨36, true, (9269/50000)⟩⟩, ⟨.polynomial 15, [69, 38, 78, 75, 80, 72, 58], ⟨369, true, (75841/500000)⟩⟩, ⟨.polynomial 16, [21, 71, 70, 45, 79, 18, 57], ⟨357, true, (159639/1000000)⟩⟩, ⟨.polynomial 58, [44, 70, 74, 84, 40, 16, 39], ⟨256, true, (6933/40000)⟩⟩, ⟨.polynomial 21, [73, 85, 80, 79, 43, 70, 53], ⟨237, true, (50159/250000)⟩⟩, ⟨.polynomial 59, [14, 66, 22, 81, 24, 74, 29], ⟨235, true, (105183/500000)⟩⟩, ⟨.polynomial 60, [23, 37, 19, 75, 81, 67, 41], ⟨479, true, (154519/1000000)⟩⟩]
def state51 : List Endpoint := [⟨479, true, (154519/1000000)⟩, ⟨235, true, (105183/500000)⟩, ⟨237, true, (50159/250000)⟩, ⟨256, true, (6933/40000)⟩, ⟨357, true, (159639/1000000)⟩, ⟨369, true, (75841/500000)⟩, ⟨36, true, (9269/50000)⟩, ⟨47, true, (16363/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 27, [6, 93, 81], ⟨34, true, (18569/50000)⟩⟩, ⟨.polynomial 61, [33, 9, 77], ⟨39, true, (399283/1000000)⟩⟩, ⟨.polynomial 28, [9, 93, 36], ⟨45, true, (77739/200000)⟩⟩, ⟨.polynomial 29, [10, 11, 3], ⟨49, true, (385499/1000000)⟩⟩, ⟨.polynomial 30, [6, 87, 80], ⟨239, true, (96659/250000)⟩⟩, ⟨.polynomial 31, [92, 8, 18], ⟨245, true, (368233/1000000)⟩⟩, ⟨.polynomial 70, [87, 84, 19], ⟨345, true, (71977/250000)⟩⟩, ⟨.polynomial 71, [40, 83, 38], ⟨349, false, (786683/1000000)⟩⟩]
def state52 : List Endpoint := [⟨349, false, (786683/1000000)⟩, ⟨345, true, (71977/250000)⟩, ⟨245, true, (368233/1000000)⟩, ⟨239, true, (96659/250000)⟩, ⟨49, true, (385499/1000000)⟩, ⟨45, true, (77739/200000)⟩, ⟨39, true, (399283/1000000)⟩, ⟨34, true, (18569/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨349, false, (786683/1000000)⟩, ⟨345, true, (71977/250000)⟩, ⟨245, true, (368233/1000000)⟩, ⟨239, true, (96659/250000)⟩, ⟨49, true, (385499/1000000)⟩, ⟨45, true, (77739/200000)⟩, ⟨39, true, (399283/1000000)⟩, ⟨34, true, (18569/50000)⟩, ⟨479, true, (154519/1000000)⟩, ⟨235, true, (105183/500000)⟩, ⟨237, true, (50159/250000)⟩, ⟨256, true, (6933/40000)⟩, ⟨357, true, (159639/1000000)⟩, ⟨369, true, (75841/500000)⟩, ⟨47, true, (16363/125000)⟩, ⟨137, true, (80773/500000)⟩, ⟨14, true, (17323/125000)⟩, ⟨248, true, (138911/1000000)⟩, ⟨389, true, (115151/1000000)⟩, ⟨358, true, (1782/15625)⟩, ⟨234, true, (33803/250000)⟩, ⟨29, true, (135613/1000000)⟩, ⟨145, true, (350791/1000000)⟩, ⟨347, true, (310289/1000000)⟩, ⟨247, true, (339211/1000000)⟩, ⟨25, true, (368549/1000000)⟩, ⟨24, true, (7409/20000)⟩, ⟨457, true, (164791/1000000)⟩, ⟨26, true, (3689/20000)⟩, ⟨179, true, (131487/1000000)⟩, ⟨269, false, (9683/15625)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 22, 23, 24, 25, 28, 31, 33, 36, 37, 42, 43, 46, 49, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 37, [48, 8, 29], ⟨149, true, (189503/500000)⟩⟩, ⟨.polynomial 39, [4, 31], ⟨236, true, (152419/1000000)⟩⟩, ⟨.polynomial 72, [22], ⟨123, true, (33803/250000)⟩⟩, ⟨.polynomial 40, [25], ⟨134, false, (649209/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (178023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [46, 67, 73, 33, 26, 43], ⟨269, false, (77459/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [47, 68, 74, 34, 75, 3, 2], ⟨136, false, (221723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [48, 69, 75, 35, 12, 9], ⟨456, true, (5101/50000)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (5101/50000)⟩, ⟨136, false, (221723/500000)⟩, ⟨269, false, (77459/125000)⟩, ⟨135, false, (178023/250000)⟩, ⟨134, false, (649209/1000000)⟩, ⟨123, true, (33803/250000)⟩, ⟨236, true, (152419/1000000)⟩, ⟨149, true, (189503/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 70, 76, 36, 12, 69], ⟨469, true, (145497/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [49, 36, 75, 23, 74, 8, 53], ⟨179, true, (32887/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [49, 2, 21, 72, 74, 65, 29], ⟨368, true, (23959/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 19, 69, 35, 82, 27, 76], ⟨17, true, (97853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [50, 20, 70, 36, 76, 67, 30], ⟨378, true, (101603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [48, 5, 66, 69, 85, 39, 38], ⟨26, true, (23061/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [49, 6, 67, 70, 24, 38, 74], ⟨267, true, (153267/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [49, 5, 66, 30, 16, 37, 65], ⟨457, true, (20613/125000)⟩⟩]
def state54 : List Endpoint := [⟨457, true, (20613/125000)⟩, ⟨267, true, (153267/1000000)⟩, ⟨26, true, (23061/125000)⟩, ⟨378, true, (101603/1000000)⟩, ⟨17, true, (97853/1000000)⟩, ⟨368, true, (23959/250000)⟩, ⟨179, true, (32887/250000)⟩, ⟨469, true, (145497/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 61, 64, 0, 42, 41, 87], ⟨27, true, (91293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 62, 65, 1, 52, 13], ⟨347, false, (529931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 8, 26, 66, 25, 87, 24], ⟨37, true, (25801/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [51, 9, 27, 67, 51], ⟨479, false, (349523/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [51, 62, 11, 66, 43, 7, 71], ⟨367, true, (62159/500000)⟩⟩, ⟨.polynomial 43, [7, 89, 83], ⟨24, true, (46311/125000)⟩⟩, ⟨.polynomial 44, [5, 88, 82], ⟨25, true, (184293/500000)⟩⟩, ⟨.polynomial 63, [37, 89, 7], ⟨45, true, (48601/125000)⟩⟩]
def state55 : List Endpoint := [⟨45, true, (48601/125000)⟩, ⟨25, true, (184293/500000)⟩, ⟨24, true, (46311/125000)⟩, ⟨367, true, (62159/500000)⟩, ⟨479, false, (349523/1000000)⟩, ⟨37, true, (25801/125000)⟩, ⟨347, false, (529931/1000000)⟩, ⟨27, true, (91293/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 64, [86, 35, 16], ⟨245, true, (73669/200000)⟩⟩, ⟨.polynomial 46, [87, 10, 72], ⟨247, true, (339267/1000000)⟩⟩, ⟨.polynomial 65, [82, 79, 18], ⟨345, true, (14401/50000)⟩⟩, ⟨.polynomial 47, [83, 6, 74], ⟨347, true, (155159/500000)⟩⟩, ⟨.polynomial 48, [84, 41, 19], ⟨349, true, (390179/1000000)⟩⟩, ⟨.polynomial 49, [44, 80, 19], ⟨139, true, (193047/500000)⟩⟩, ⟨.polynomial 50, [14, 78, 75], ⟨145, true, (43863/125000)⟩⟩, ⟨.polynomial 0, [79, 39, 21], ⟨149, true, (379067/1000000)⟩⟩]
def state56 : List Endpoint := [⟨149, true, (379067/1000000)⟩, ⟨145, true, (43863/125000)⟩, ⟨139, true, (193047/500000)⟩, ⟨349, true, (390179/1000000)⟩, ⟨347, true, (155159/500000)⟩, ⟨345, true, (14401/50000)⟩, ⟨247, true, (339267/1000000)⟩, ⟨245, true, (73669/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨149, true, (379067/1000000)⟩, ⟨145, true, (43863/125000)⟩, ⟨139, true, (193047/500000)⟩, ⟨349, true, (390179/1000000)⟩, ⟨347, true, (155159/500000)⟩, ⟨345, true, (14401/50000)⟩, ⟨247, true, (339267/1000000)⟩, ⟨245, true, (73669/200000)⟩, ⟨45, true, (48601/125000)⟩, ⟨25, true, (184293/500000)⟩, ⟨24, true, (46311/125000)⟩, ⟨479, false, (349523/1000000)⟩, ⟨37, true, (25801/125000)⟩, ⟨347, false, (529931/1000000)⟩, ⟨457, true, (20613/125000)⟩, ⟨26, true, (23061/125000)⟩, ⟨17, true, (97853/1000000)⟩, ⟨368, true, (23959/250000)⟩, ⟨179, true, (32887/250000)⟩, ⟨469, true, (145497/1000000)⟩, ⟨136, false, (221723/500000)⟩, ⟨269, false, (77459/125000)⟩, ⟨135, false, (178023/250000)⟩, ⟨134, false, (649209/1000000)⟩, ⟨236, true, (152419/1000000)⟩, ⟨349, false, (786683/1000000)⟩, ⟨239, true, (96659/250000)⟩, ⟨235, true, (105183/500000)⟩, ⟨237, true, (50159/250000)⟩, ⟨357, true, (159639/1000000)⟩, ⟨369, true, (75841/500000)⟩, ⟨248, true, (138911/1000000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 35, 41, 42, 44, 45, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 51, [47, 19, 43], ⟨489, true, (331497/1000000)⟩⟩, ⟨.polynomial 3, [65, 62, 27, 32, 38], ⟨234, true, (135393/1000000)⟩⟩, ⟨.polynomial 66, [57, 19, 56, 55, 22], ⟨358, true, (57067/500000)⟩⟩, ⟨.polynomial 73, [56, 33, 5, 20, 23], ⟨389, true, (28813/250000)⟩⟩, ⟨.polynomial 67, [12, 66, 72, 11, 46], ⟨456, true, (102051/1000000)⟩⟩, ⟨.polynomial 6, [3, 4, 66, 61, 30], ⟨248, true, (27819/200000)⟩⟩, ⟨.polynomial 8, [77, 6, 71, 69, 44], ⟨14, true, (138649/1000000)⟩⟩, ⟨.polynomial 54, [33, 58, 67, 10, 46], ⟨359, true, (165811/1000000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (165811/1000000)⟩, ⟨14, true, (138649/1000000)⟩, ⟨248, true, (27819/200000)⟩, ⟨456, true, (102051/1000000)⟩, ⟨389, true, (28813/250000)⟩, ⟨358, true, (57067/500000)⟩, ⟨234, true, (135393/1000000)⟩, ⟨489, true, (331497/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 12, [66, 74, 57, 78, 12, 75, 49], ⟨137, true, (3231/20000)⟩⟩, ⟨.polynomial 56, [54, 21, 11, 75, 1, 25, 31], ⟨79, true, (50083/500000)⟩⟩, ⟨.polynomial 57, [3, 39, 59, 80, 26, 15, 32], ⟨47, true, (32761/250000)⟩⟩, ⟨.polynomial 16, [18, 63, 62, 39, 71, 15, 50], ⟨357, true, (39929/250000)⟩⟩, ⟨.polynomial 58, [39, 62, 66, 75, 36, 13, 35], ⟨256, true, (86767/500000)⟩⟩, ⟨.polynomial 21, [65, 76, 72, 71, 39, 62, 46], ⟨237, true, (200637/1000000)⟩⟩, ⟨.polynomial 59, [12, 58, 19, 73, 21, 66, 25], ⟨235, true, (52667/250000)⟩⟩, ⟨.polynomial 60, [20, 33, 16, 67, 73, 59, 37], ⟨479, true, (77331/500000)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (77331/500000)⟩, ⟨235, true, (52667/250000)⟩, ⟨237, true, (200637/1000000)⟩, ⟨256, true, (86767/500000)⟩, ⟨357, true, (39929/250000)⟩, ⟨47, true, (32761/250000)⟩, ⟨79, true, (50083/500000)⟩, ⟨137, true, (3231/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 28, [5, 82, 30], ⟨45, true, (97237/250000)⟩⟩, ⟨.polynomial 29, [6, 7, 1], ⟨49, true, (24117/62500)⟩⟩, ⟨.polynomial 30, [4, 77, 70], ⟨239, true, (386637/1000000)⟩⟩, ⟨.polynomial 31, [81, 6, 14], ⟨245, true, (73717/200000)⟩⟩, ⟨.polynomial 70, [77, 74, 15], ⟨345, true, (288051/1000000)⟩⟩, ⟨.polynomial 71, [34, 73, 32], ⟨349, false, (393227/500000)⟩⟩, ⟨.polynomial 37, [71, 6, 40], ⟨149, true, (37921/100000)⟩⟩, ⟨.polynomial 39, [4, 44], ⟨236, true, (30487/200000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (30487/200000)⟩, ⟨149, true, (37921/100000)⟩, ⟨349, false, (393227/500000)⟩, ⟨345, true, (288051/1000000)⟩, ⟨245, true, (73717/200000)⟩, ⟨239, true, (386637/1000000)⟩, ⟨49, true, (24117/62500)⟩, ⟨45, true, (97237/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 72, [22], ⟨123, true, (135393/1000000)⟩⟩, ⟨.polynomial 40, [26], ⟨134, false, (81137/125000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (711949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [69, 89, 95, 42, 96, 2, 1], ⟨136, false, (443339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [70, 90, 96, 43, 11, 8], ⟨456, true, (51051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [71, 91, 97, 44, 11, 90], ⟨469, true, (145547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 44, 96, 19, 95, 7, 75], ⟨179, true, (16447/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [71, 2, 18, 93, 95, 87, 28], ⟨368, true, (11981/125000)⟩⟩]
def state60 : List Endpoint := [⟨368, true, (11981/125000)⟩, ⟨179, true, (16447/125000)⟩, ⟨469, true, (145547/1000000)⟩, ⟨456, true, (51051/500000)⟩, ⟨136, false, (443339/1000000)⟩, ⟨135, false, (711949/1000000)⟩, ⟨134, false, (81137/125000)⟩, ⟨123, true, (135393/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨368, true, (11981/125000)⟩, ⟨179, true, (16447/125000)⟩, ⟨469, true, (145547/1000000)⟩, ⟨456, true, (51051/500000)⟩, ⟨136, false, (443339/1000000)⟩, ⟨135, false, (711949/1000000)⟩, ⟨134, false, (81137/125000)⟩, ⟨236, true, (30487/200000)⟩, ⟨349, false, (393227/500000)⟩, ⟨345, true, (288051/1000000)⟩, ⟨239, true, (386637/1000000)⟩, ⟨479, true, (77331/500000)⟩, ⟨235, true, (52667/250000)⟩, ⟨256, true, (86767/500000)⟩, ⟨357, true, (39929/250000)⟩, ⟨47, true, (32761/250000)⟩, ⟨137, true, (3231/20000)⟩, ⟨14, true, (138649/1000000)⟩, ⟨248, true, (27819/200000)⟩, ⟨389, true, (28813/250000)⟩, ⟨145, true, (43863/125000)⟩, ⟨347, true, (155159/500000)⟩, ⟨247, true, (339267/1000000)⟩, ⟨25, true, (184293/500000)⟩, ⟨24, true, (46311/125000)⟩, ⟨489, false, (342598695663/500000000000)⟩, ⟨149, false, (574071/1000000)⟩, ⟨145, false, (574071/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (140533460653/250000000000)⟩, ⟨289, false, (873383/1000000)⟩, ⟨129, false, (134988562507/250000000000)⟩, ⟨249, false, (873383/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (109466539347/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (425929/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (462350579053/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 16, 17, 19, 20, 21, 23, 25, 26, 28, 33, 36, 38, 41, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 11, 52, 22, 62, 17, 57], ⟨17, true, (4893/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [33, 12, 53, 23, 57, 50, 20], ⟨378, true, (101643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [31, 5, 49, 52, 65, 26, 25], ⟨26, true, (184501/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [31, 4, 48, 19, 12, 23, 47], ⟨457, true, (32991/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 43, 46, 0, 33, 10], ⟨347, false, (264927/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [31, 6, 16, 47, 31], ⟨479, false, (69899/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [31, 42, 8, 46, 27, 4, 51], ⟨367, true, (124331/1000000)⟩⟩, ⟨.polynomial 63, [22, 65, 3], ⟨45, true, (388999/1000000)⟩⟩]
def state61 : List Endpoint := [⟨45, true, (388999/1000000)⟩, ⟨367, true, (124331/1000000)⟩, ⟨479, false, (69899/200000)⟩, ⟨347, false, (264927/500000)⟩, ⟨457, true, (32991/200000)⟩, ⟨26, true, (184501/1000000)⟩, ⟨378, true, (101643/1000000)⟩, ⟨17, true, (4893/50000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 64, [62, 21, 11], ⟨245, true, (92159/250000)⟩⟩, ⟨.polynomial 65, [59, 56, 12], ⟨345, true, (144051/500000)⟩⟩, ⟨.polynomial 47, [60, 3, 51], ⟨347, true, (310331/1000000)⟩⟩, ⟨.polynomial 49, [27, 56, 12], ⟨139, true, (193063/500000)⟩⟩, ⟨.polynomial 50, [8, 54, 51], ⟨145, true, (70191/200000)⟩⟩, ⟨.polynomial 0, [55, 24, 14], ⟨149, true, (189619/500000)⟩⟩, ⟨.polynomial 51, [54, 16, 50], ⟨489, true, (331547/1000000)⟩⟩, ⟨.polynomial 3, [71, 68, 25, 33, 45], ⟨234, true, (67737/500000)⟩⟩]
def state62 : List Endpoint := [⟨234, true, (67737/500000)⟩, ⟨489, true, (331547/1000000)⟩, ⟨149, true, (189619/500000)⟩, ⟨145, true, (70191/200000)⟩, ⟨139, true, (193063/500000)⟩, ⟨347, true, (310331/1000000)⟩, ⟨345, true, (144051/500000)⟩, ⟨245, true, (92159/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [64, 16, 63, 62, 20], ⟨358, true, (114173/1000000)⟩⟩, ⟨.polynomial 67, [9, 71, 77, 8, 52], ⟨456, true, (25529/250000)⟩⟩, ⟨.polynomial 6, [2, 3, 71, 67, 26], ⟨248, true, (139179/1000000)⟩⟩, ⟨.polynomial 8, [81, 5, 76, 74, 50], ⟨14, true, (138679/1000000)⟩⟩, ⟨.polynomial 12, [71, 78, 62, 81, 9, 79, 54], ⟨137, true, (161551/1000000)⟩⟩, ⟨.polynomial 57, [1, 35, 63, 82, 20, 11, 26], ⟨47, true, (131107/1000000)⟩⟩, ⟨.polynomial 58, [34, 65, 69, 77, 29, 9, 28], ⟨256, true, (43407/250000)⟩⟩, ⟨.polynomial 74, [74, 59, 9, 23, 11, 63, 31], ⟨168, true, (71123/500000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (71123/500000)⟩, ⟨256, true, (43407/250000)⟩, ⟨47, true, (131107/1000000)⟩, ⟨137, true, (161551/1000000)⟩, ⟨14, true, (138679/1000000)⟩, ⟨248, true, (139179/1000000)⟩, ⟨456, true, (25529/250000)⟩, ⟨358, true, (114173/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨168, true, (71123/500000)⟩, ⟨256, true, (43407/250000)⟩, ⟨47, true, (131107/1000000)⟩, ⟨137, true, (161551/1000000)⟩, ⟨248, true, (139179/1000000)⟩, ⟨456, true, (25529/250000)⟩, ⟨358, true, (114173/1000000)⟩, ⟨145, true, (70191/200000)⟩, ⟨345, true, (144051/500000)⟩, ⟨479, false, (69899/200000)⟩, ⟨347, false, (264927/500000)⟩, ⟨457, true, (32991/200000)⟩, ⟨26, true, (184501/1000000)⟩, ⟨179, true, (16447/125000)⟩, ⟨135, false, (711949/1000000)⟩, ⟨239, true, (386637/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (873383/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 5, 6, 7, 11, 14, 18, 19, 20, 21, 25, 29, 34, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 86, 87] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 60, [8, 13, 7, 29, 33, 22, 14], ⟨479, true, (77363/500000)⟩⟩, ⟨.polynomial 28, [3, 40, 12], ⟨45, true, (194531/500000)⟩⟩, ⟨.polynomial 31, [38, 3, 7], ⟨245, true, (46093/125000)⟩⟩, ⟨.polynomial 70, [35, 33, 8], ⟨345, true, (72029/250000)⟩⟩, ⟨.polynomial 71, [14, 33, 13], ⟨349, false, (786349/1000000)⟩⟩, ⟨.polynomial 37, [32, 4, 18], ⟨149, true, (189651/500000)⟩⟩, ⟨.polynomial 41, [2], ⟨135, false, (177971/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [27, 43, 47, 19, 5, 4], ⟨456, true, (102139/1000000)⟩⟩]
def state64 : List Endpoint := [⟨456, true, (102139/1000000)⟩, ⟨135, false, (177971/250000)⟩, ⟨149, true, (189651/500000)⟩, ⟨349, false, (786349/1000000)⟩, ⟨345, true, (72029/250000)⟩, ⟨245, true, (46093/125000)⟩, ⟨45, true, (194531/500000)⟩, ⟨479, true, (77363/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [27, 19, 47, 10, 46, 2, 31], ⟨179, true, (32897/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [27, 1, 10, 45, 46, 40, 15], ⟨368, true, (95853/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [26, 1, 39, 13, 6, 17, 38], ⟨457, true, (164977/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [27, 2, 40, 14, 1, 11, 32], ⟨678, true, (100181/1000000)⟩⟩, ⟨.polynomial 65, [44, 42, 4], ⟨345, true, (288139/1000000)⟩⟩, ⟨.polynomial 50, [2, 40, 37], ⟨145, true, (350977/1000000)⟩⟩, ⟨.polynomial 75, [40, 39, 2], ⟨478, true, (286181/1000000)⟩⟩, ⟨.polynomial 3, [52, 50, 30, 19, 32], ⟨234, true, (135511/1000000)⟩⟩]
def state65 : List Endpoint := [⟨234, true, (135511/1000000)⟩, ⟨478, true, (286181/1000000)⟩, ⟨145, true, (350977/1000000)⟩, ⟨345, true, (288139/1000000)⟩, ⟨678, true, (100181/1000000)⟩, ⟨457, true, (164977/1000000)⟩, ⟨368, true, (95853/1000000)⟩, ⟨179, true, (32897/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨234, true, (135511/1000000)⟩, ⟨478, true, (286181/1000000)⟩, ⟨145, true, (350977/1000000)⟩, ⟨345, true, (288139/1000000)⟩, ⟨368, true, (95853/1000000)⟩, ⟨179, true, (32897/250000)⟩, ⟨135, false, (177971/250000)⟩, ⟨349, false, (786349/1000000)⟩, ⟨239, true, (386637/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425929/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 6, 7, 9, 11, 31, 37, 38, 41, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 76, [0, 9, 18, 4, 8, 11, 7], ⟨268, true, (146349/1000000)⟩⟩, ⟨.polynomial 60, [4, 6, 3, 14, 17, 11, 7], ⟨479, true, (30951/200000)⟩⟩, ⟨.polynomial 37, [14, 0, 7], ⟨149, true, (379343/1000000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (379343/1000000)⟩, ⟨479, true, (30951/200000)⟩, ⟨268, true, (146349/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-386637/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-379343/1000000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-286181/1000000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-146349/1000000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor25 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨239, true, (386637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((386637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (379343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((379343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (286181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((286181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (146349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((146349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((124751/1000000),(573713/1000000)), ((127349/1000000),(60763/125000)), ((513907/1000000),(17453/20000)), ((426287/1000000),(855023/1000000)), ((213121/500000),(17453/20000)), ((426287/1000000),(855023/1000000)), ((271481/500000),(220/251)), ((113901/500000),(727683/1000000)), ((52921/250000),(305191/500000)), ((259621/500000),(875247/1000000)), ((10836/15625),1), ((124753/1000000),(500291/1000000)), ((127349/1000000),(273293/500000)), ((161117/200000),1)]

def box0 : Box := [((15567/125000),(574071/1000000)), ((126637/1000000),(486747/1000000)), ((256637/500000),(436681/500000)), ((425929/1000000),(214729/250000)), ((425739/1000000),(109173/125000)), ((425929/1000000),(214729/250000)), ((270603/500000),(220/251)), ((112441/500000),(732517/1000000)), ((104919/500000),(122397/200000)), ((518739/1000000),(437793/500000)), ((138057/200000),1), ((6227/50000),(504757/1000000)), ((126637/1000000),(136937/250000)), ((804391/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(15567/125000)⟩, ⟨1,1,true,(126637/1000000)⟩, ⟨2,12,true,(126637/1000000)⟩, ⟨3,11,true,(6227/50000)⟩, ⟨4,1,false,(486747/1000000)⟩, ⟨4,2,true,(256637/500000)⟩, ⟨5,12,false,(136937/250000)⟩, ⟨6,2,false,(436681/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15567/125000),(574071/1000000)), ((126637/1000000),(486747/1000000)), ((256637/500000),(436681/500000)), ((425929/1000000),(214729/250000)), ((425739/1000000),(109173/125000)), ((425929/1000000),(107063/125000)), ((270603/500000),(220/251)), ((22639/100000),(732517/1000000)), ((105369/500000),(122397/200000)), ((518929/1000000),(43773/50000)), ((692123/1000000),1), ((6227/50000),(7863/15625)), ((126637/1000000),(136937/250000)), ((100659/125000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(692123/1000000)⟩, ⟨7,5,false,(107063/125000)⟩, ⟨7,13,true,(100659/125000)⟩, ⟨8,11,false,(7863/15625)⟩, ⟨9,9,false,(43773/50000)⟩, ⟨10,9,true,(518929/1000000)⟩, ⟨11,7,true,(22639/100000)⟩, ⟨12,8,true,(105369/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15567/125000),(574071/1000000)), ((126637/1000000),(486747/1000000)), ((256637/500000),(174589/200000)), ((425929/1000000),(107063/125000)), ((425739/1000000),(174589/200000)), ((425929/1000000),(107063/125000)), ((542153/1000000),(220/251)), ((226821/1000000),(45671/62500)), ((105369/500000),(9553/15625)), ((518929/1000000),(43773/50000)), ((692123/1000000),1), ((6227/50000),(7863/15625)), ((126637/1000000),(136937/250000)), ((100659/125000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(542153/1000000)⟩, ⟨14,8,false,(9553/15625)⟩, ⟨15,7,true,(226821/1000000)⟩, ⟨16,7,false,(45671/62500)⟩, ⟨17,3,false,(107063/125000)⟩, ⟨18,4,false,(436681/500000)⟩, ⟨19,2,false,(174589/200000)⟩, ⟨20,4,false,(174589/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124683/1000000),(573857/1000000)), ((63527/500000),(486747/1000000)), ((256637/500000),(174589/200000)), ((426143/1000000),(107063/125000)), ((425929/1000000),(174589/200000)), ((426143/1000000),(107063/125000)), ((542153/1000000),(220/251)), ((226821/1000000),(45671/62500)), ((105369/500000),(9553/15625)), ((518929/1000000),(43773/50000)), ((692123/1000000),1), ((6227/50000),(503181/1000000)), ((63527/500000),(136937/250000)), ((100659/125000),1)]
def cutGroup3 : List Cut := [⟨21,12,true,(63527/500000)⟩, ⟨22,1,true,(63527/500000)⟩, ⟨23,4,true,(425929/1000000)⟩, ⟨24,3,true,(426143/1000000)⟩, ⟨25,0,false,(573857/1000000)⟩, ⟨26,11,false,(503181/1000000)⟩, ⟨27,5,true,(426143/1000000)⟩, ⟨0,0,true,(124683/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124683/1000000),(573857/1000000)), ((3177/25000),(121577/250000)), ((513717/1000000),(21823/25000)), ((426143/1000000),(107063/125000)), ((425929/1000000),(174589/200000)), ((426143/1000000),(107063/125000)), ((542153/1000000),(220/251)), ((226821/1000000),(45671/62500)), ((105369/500000),(9553/15625)), ((518929/1000000),(43773/50000)), ((693089/1000000),1), ((124687/1000000),(503181/1000000)), ((3177/25000),(27347/50000)), ((100659/125000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(3177/25000)⟩, ⟨2,12,true,(3177/25000)⟩, ⟨3,11,true,(124687/1000000)⟩, ⟨4,1,false,(121577/250000)⟩, ⟨4,2,true,(513717/1000000)⟩, ⟨5,12,false,(27347/50000)⟩, ⟨6,2,false,(21823/25000)⟩, ⟨6,10,true,(693089/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124683/1000000),(573857/1000000)), ((3177/25000),(121577/250000)), ((513717/1000000),(21823/25000)), ((426143/1000000),(107063/125000)), ((425929/1000000),(174589/200000)), ((426143/1000000),(855477/1000000)), ((542567/1000000),(220/251)), ((227369/1000000),(45671/62500)), ((211397/1000000),(9553/15625)), ((519143/1000000),(875313/1000000)), ((693089/1000000),1), ((124687/1000000),(501283/1000000)), ((3177/25000),(27347/50000)), ((402743/500000),1)]
def cutGroup5 : List Cut := [⟨7,5,false,(855477/1000000)⟩, ⟨7,13,true,(402743/500000)⟩, ⟨8,11,false,(501283/1000000)⟩, ⟨9,9,false,(875313/1000000)⟩, ⟨10,9,true,(519143/1000000)⟩, ⟨11,7,true,(227369/1000000)⟩, ⟨12,8,true,(211397/1000000)⟩, ⟨13,6,true,(542567/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124683/1000000),(573857/1000000)), ((63629/500000),(121577/250000)), ((513717/1000000),(872741/1000000)), ((426143/1000000),(855477/1000000)), ((425929/1000000),(872741/1000000)), ((426143/1000000),(855477/1000000)), ((542567/1000000),(220/251)), ((227369/1000000),(182149/250000)), ((211397/1000000),(61069/100000)), ((519143/1000000),(875313/1000000)), ((693089/1000000),1), ((124687/1000000),(501283/1000000)), ((63629/500000),(27347/50000)), ((402743/500000),1)]
def cutGroup6 : List Cut := [⟨14,8,false,(61069/100000)⟩, ⟨16,7,false,(182149/250000)⟩, ⟨17,3,false,(855477/1000000)⟩, ⟨18,4,false,(21823/25000)⟩, ⟨19,2,false,(872741/1000000)⟩, ⟨20,4,false,(872741/1000000)⟩, ⟨21,12,true,(63629/500000)⟩, ⟨22,1,true,(63629/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124751/1000000),(573757/1000000)), ((12727/100000),(121577/250000)), ((513717/1000000),(872741/1000000)), ((213121/500000),(855477/1000000)), ((426143/1000000),(872741/1000000)), ((213121/500000),(855477/1000000)), ((542567/1000000),(220/251)), ((227369/1000000),(182149/250000)), ((211397/1000000),(61069/100000)), ((519143/1000000),(875313/1000000)), ((693089/1000000),1), ((124753/1000000),(501283/1000000)), ((12727/100000),(27347/50000)), ((402743/500000),1)]
def cutGroup7 : List Cut := [⟨23,4,true,(426143/1000000)⟩, ⟨24,3,true,(213121/500000)⟩, ⟨25,0,false,(573757/1000000)⟩, ⟨27,5,true,(213121/500000)⟩, ⟨0,0,true,(124751/1000000)⟩, ⟨1,1,true,(12727/100000)⟩, ⟨2,12,true,(12727/100000)⟩, ⟨3,11,true,(124753/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124751/1000000),(573757/1000000)), ((12727/100000),(60763/125000)), ((513907/1000000),(872729/1000000)), ((213121/500000),(855477/1000000)), ((426143/1000000),(872741/1000000)), ((213121/500000),(855023/1000000)), ((542567/1000000),(220/251)), ((227369/1000000),(182149/250000)), ((211397/1000000),(61069/100000)), ((519143/1000000),(875313/1000000)), ((10836/15625),1), ((124753/1000000),(500291/1000000)), ((12727/100000),(273293/500000)), ((161117/200000),1)]
def cutGroup8 : List Cut := [⟨4,1,false,(60763/125000)⟩, ⟨4,2,true,(513907/1000000)⟩, ⟨5,12,false,(273293/500000)⟩, ⟨6,2,false,(872729/1000000)⟩, ⟨6,10,true,(10836/15625)⟩, ⟨7,5,false,(855023/1000000)⟩, ⟨7,13,true,(161117/200000)⟩, ⟨8,11,false,(500291/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124751/1000000),(573757/1000000)), ((12727/100000),(60763/125000)), ((513907/1000000),(872729/1000000)), ((213121/500000),(855023/1000000)), ((426143/1000000),(872741/1000000)), ((213121/500000),(855023/1000000)), ((271481/500000),(220/251)), ((113901/500000),(727683/1000000)), ((52921/250000),(305191/500000)), ((259621/500000),(875247/1000000)), ((10836/15625),1), ((124753/1000000),(500291/1000000)), ((12727/100000),(273293/500000)), ((161117/200000),1)]
def cutGroup9 : List Cut := [⟨9,9,false,(875247/1000000)⟩, ⟨10,9,true,(259621/500000)⟩, ⟨11,7,true,(113901/500000)⟩, ⟨12,8,true,(52921/250000)⟩, ⟨13,6,true,(271481/500000)⟩, ⟨14,8,false,(305191/500000)⟩, ⟨16,7,false,(727683/1000000)⟩, ⟨17,3,false,(855023/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124751/1000000),(573713/1000000)), ((127349/1000000),(60763/125000)), ((513907/1000000),(17453/20000)), ((426287/1000000),(855023/1000000)), ((213121/500000),(17453/20000)), ((213121/500000),(855023/1000000)), ((271481/500000),(220/251)), ((113901/500000),(727683/1000000)), ((52921/250000),(305191/500000)), ((259621/500000),(875247/1000000)), ((10836/15625),1), ((124753/1000000),(500291/1000000)), ((127349/1000000),(273293/500000)), ((161117/200000),1)]
def cutGroup10 : List Cut := [⟨18,4,false,(872729/1000000)⟩, ⟨19,2,false,(17453/20000)⟩, ⟨20,4,false,(17453/20000)⟩, ⟨21,12,true,(127349/1000000)⟩, ⟨22,1,true,(127349/1000000)⟩, ⟨23,4,true,(213121/500000)⟩, ⟨24,3,true,(426287/1000000)⟩, ⟨25,0,false,(573713/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨27,5,true,(426287/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmmpmpmm
