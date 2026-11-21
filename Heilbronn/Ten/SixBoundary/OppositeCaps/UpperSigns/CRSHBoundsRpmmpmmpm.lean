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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmpm

/-! The scalar contradiction of the CR/SH route BoundsRpmmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpmmpm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21657389062093/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((337856085817/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-253979/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2286478092909/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,7,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht5 (by rfl)
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (76042307598799/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (343758939713/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((343758939713/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (143931611/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((143931611/251000000))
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
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (107068389/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-107068389/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (76042307598799/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-76042307598799/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (261241060287/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-261241060287/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 65, 23], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [81, 72, 78, 74, 23], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [79, 64, 76, 68, 19], ⟨29, true, (243/2500)⟩⟩, ⟨.polynomial 3, [60, 41, 58, 43, 16], ⟨148, true, (42753/250000)⟩⟩, ⟨.polynomial 4, [77, 44, 75, 55, 11], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [62, 37, 59, 41, 7], ⟨127, true, (29791/250000)⟩⟩, ⟨.polynomial 6, [56, 38, 52, 42, 8], ⟨137, true, (155083/1000000)⟩⟩, ⟨.polynomial 7, [79, 36, 69, 45, 25], ⟨489, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (103239/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (42753/250000)⟩, ⟨29, true, (243/2500)⟩, ⟨13, true, (54497/500000)⟩, ⟨69, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 34, 70, 36, 25], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [78, 1, 71, 46, 29], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 10, [73, 1, 72, 34, 9], ⟨789, true, (109657/1000000)⟩⟩, ⟨.polynomial 11, [39, 90, 76, 68, 78, 67, 23], ⟨16, true, (307/2500)⟩⟩, ⟨.polynomial 12, [86, 54, 74, 72, 9, 55, 21], ⟨36, true, (93817/1000000)⟩⟩, ⟨.polynomial 13, [86, 49, 84, 61, 11, 52, 20], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 14, [86, 41, 6, 82, 76, 50, 34], ⟨178, true, (477/4000)⟩⟩, ⟨.polynomial 15, [39, 82, 78, 43, 79, 0, 15], ⟨67, true, (98357/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (98357/1000000)⟩, ⟨178, true, (477/4000)⟩, ⟨47, true, (78287/500000)⟩, ⟨36, true, (93817/1000000)⟩, ⟨16, true, (307/2500)⟩, ⟨789, true, (109657/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨689, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [95, 7, 72, 78, 92, 8, 25], ⟨46, true, (106619/1000000)⟩⟩, ⟨.polynomial 17, [4, 0, 66], ⟨34, true, (73359/250000)⟩⟩, ⟨.polynomial 18, [1, 83, 52], ⟨48, true, (292619/1000000)⟩⟩, ⟨.polynomial 19, [5, 82, 52], ⟨49, true, (171287/500000)⟩⟩, ⟨.polynomial 20, [8, 85, 48], ⟨18, true, (193/625)⟩⟩, ⟨.polynomial 21, [5, 84, 45], ⟨69, true, (284357/1000000)⟩⟩, ⟨.polynomial 22, [75, 16, 54], ⟨125, true, (76291/250000)⟩⟩, ⟨.polynomial 23, [16, 64, 50], ⟨139, true, (341083/1000000)⟩⟩]
def state2 : List Endpoint := [⟨139, true, (341083/1000000)⟩, ⟨125, true, (76291/250000)⟩, ⟨69, true, (284357/1000000)⟩, ⟨18, true, (193/625)⟩, ⟨49, true, (171287/500000)⟩, ⟨48, true, (292619/1000000)⟩, ⟨34, true, (73359/250000)⟩, ⟨46, true, (106619/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 51, 13], ⟨189, true, (321907/1000000)⟩⟩, ⟨.polynomial 25, [73, 33], ⟨357, true, (18841/125000)⟩⟩, ⟨.polynomial 26, [87], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 27, [98], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 28, [68], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [50, 63, 94, 12, 109, 90, 88], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 62, 98, 100, 109, 88, 87], ⟨247, true, (49719/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 63, 99, 101, 12, 69, 27], ⟨478, true, (132121/1000000)⟩⟩]
def state3 : List Endpoint := [⟨478, true, (132121/1000000)⟩, ⟨247, true, (49719/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (18841/125000)⟩, ⟨189, true, (321907/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [49, 60, 97, 20, 98, 47], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [50, 61, 98, 21, 28, 73, 71], ⟨456, true, (26033/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [51, 62, 99, 22, 14, 69, 26], ⟨469, true, (77253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [52, 63, 100, 23, 51, 35], ⟨169, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [53, 64, 101, 24, 98, 11], ⟨689, true, (3921/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 61, 100, 21, 99, 0], ⟨789, true, (58759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [52, 87, 94, 8, 11, 95], ⟨126, true, (115189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [53, 88, 95, 9, 33, 32, 75], ⟨167, true, (21087/200000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (21087/200000)⟩, ⟨126, true, (115189/1000000)⟩, ⟨789, true, (58759/500000)⟩, ⟨689, true, (3921/31250)⟩, ⟨169, false, (573089/1000000)⟩, ⟨469, true, (77253/500000)⟩, ⟨456, true, (26033/200000)⟩, ⟨69, false, (1297/2000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [51, 72, 34, 93, 54, 48, 11], ⟨347, false, (678651/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 69, 93, 2, 10, 77, 9], ⟨467, true, (1101/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [1, 0, 86, 91, 122, 121, 117], ⟨26, true, (102273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [50, 75, 36, 17, 49, 48], ⟨378, false, (577921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [49, 72, 87, 89, 92, 80, 12], ⟨467, true, (61671/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [49, 72, 86, 38, 96, 85, 82], ⟨457, true, (122181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [2, 71, 89, 90, 18, 114, 25], ⟨16, true, (78829/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 79, 83, 1, 126, 125, 124], ⟨27, true, (117057/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (117057/1000000)⟩, ⟨16, true, (78829/500000)⟩, ⟨457, true, (122181/1000000)⟩, ⟨467, true, (61671/500000)⟩, ⟨378, false, (577921/1000000)⟩, ⟨26, true, (102273/1000000)⟩, ⟨467, true, (1101/10000)⟩, ⟨347, false, (678651/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨27, true, (117057/1000000)⟩, ⟨16, true, (78829/500000)⟩, ⟨457, true, (122181/1000000)⟩, ⟨467, true, (61671/500000)⟩, ⟨378, false, (577921/1000000)⟩, ⟨26, true, (102273/1000000)⟩, ⟨167, true, (21087/200000)⟩, ⟨789, true, (58759/500000)⟩, ⟨689, true, (3921/31250)⟩, ⟨169, false, (573089/1000000)⟩, ⟨469, true, (77253/500000)⟩, ⟨456, true, (26033/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨236, true, (28993/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨125, true, (76291/250000)⟩, ⟨69, true, (284357/1000000)⟩, ⟨18, true, (193/625)⟩, ⟨48, true, (292619/1000000)⟩, ⟨34, true, (73359/250000)⟩, ⟨46, true, (106619/1000000)⟩, ⟨178, true, (477/4000)⟩, ⟨589, true, (55607/500000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 33, 38, 41, 49, 50, 51, 53, 55, 56, 57, 60, 61, 62, 63, 65, 66, 67, 68, 69, 72, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 97, 99, 100, 101, 103, 104, 105, 107, 110, 111, 113, 114, 116, 117, 118, 119, 121, 122, 125, 127, 128] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [28, 48, 51, 2, 22, 77, 15], ⟨37, true, (64399/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [29, 49, 52, 3, 68, 19], ⟨127, true, (59761/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [30, 50, 53, 4, 34, 16], ⟨347, false, (281707/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [30, 47, 52, 54, 26, 4, 22], ⟨67, true, (2251/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [31, 48, 53, 55, 25, 24, 73], ⟨78, true, (360963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [32, 49, 54, 56, 55, 50, 13], ⟨678, true, (49157/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 49, 50, 12, 60, 17, 58], ⟨457, true, (64607/500000)⟩⟩, ⟨.polynomial 29, [6, 77, 62], ⟨39, true, (101599/200000)⟩⟩]
def state6 : List Endpoint := [⟨39, true, (101599/200000)⟩, ⟨457, true, (64607/500000)⟩, ⟨678, true, (49157/500000)⟩, ⟨78, true, (360963/1000000)⟩, ⟨67, true, (2251/15625)⟩, ⟨347, false, (281707/500000)⟩, ⟨127, true, (59761/500000)⟩, ⟨37, true, (64399/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [9, 79, 53], ⟨18, true, (171829/500000)⟩⟩, ⟨.polynomial 31, [22, 75, 70], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 32, [74, 8, 58], ⟨125, true, (152761/500000)⟩⟩, ⟨.polynomial 33, [72, 69, 14], ⟨347, true, (154671/500000)⟩⟩, ⟨.polynomial 34, [73, 68, 22], ⟨349, true, (170253/500000)⟩⟩, ⟨.polynomial 35, [70, 69, 21], ⟨389, true, (19467/62500)⟩⟩, ⟨.polynomial 36, [7, 65, 62], ⟨145, true, (157607/500000)⟩⟩, ⟨.polynomial 37, [21, 59, 58], ⟨169, true, (58287/200000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (58287/200000)⟩, ⟨145, true, (157607/500000)⟩, ⟨389, true, (19467/62500)⟩, ⟨349, true, (170253/500000)⟩, ⟨347, true, (154671/500000)⟩, ⟨125, true, (152761/500000)⟩, ⟨234, true, (75493/250000)⟩, ⟨18, true, (171829/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [40, 60, 23], ⟨189, true, (41221/125000)⟩⟩, ⟨.polynomial 39, [7, 34, 33, 4, 31], ⟨239, true, (34327/125000)⟩⟩, ⟨.polynomial 3, [85, 71, 83, 3, 53], ⟨148, true, (37131/200000)⟩⟩, ⟨.polynomial 4, [96, 4, 95, 81, 50], ⟨45, true, (229799/1000000)⟩⟩, ⟨.polynomial 5, [87, 68, 9, 71, 48], ⟨127, true, (5979/50000)⟩⟩, ⟨.polynomial 40, [99, 7, 90, 89, 54], ⟨38, true, (21337/200000)⟩⟩, ⟨.polynomial 7, [43, 47, 91, 75, 61], ⟨489, true, (22153/200000)⟩⟩, ⟨.polynomial 8, [94, 6, 92, 68, 61], ⟨689, true, (126443/1000000)⟩⟩]
def state8 : List Endpoint := [⟨689, true, (126443/1000000)⟩, ⟨489, true, (22153/200000)⟩, ⟨38, true, (21337/200000)⟩, ⟨127, true, (5979/50000)⟩, ⟨45, true, (229799/1000000)⟩, ⟨148, true, (37131/200000)⟩, ⟨239, true, (34327/125000)⟩, ⟨189, true, (41221/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [98, 1, 93, 76, 65], ⟨589, true, (28429/250000)⟩⟩, ⟨.polynomial 10, [95, 1, 94, 68, 37], ⟨789, true, (117657/1000000)⟩⟩, ⟨.polynomial 41, [10, 4, 82, 17, 43, 97, 63], ⟨136, true, (54063/500000)⟩⟩, ⟨.polynomial 42, [72, 19, 98, 44, 18, 83, 56], ⟨16, true, (4019/25000)⟩⟩, ⟨.polynomial 13, [105, 79, 104, 16, 43, 21, 59], ⟨47, true, (97899/500000)⟩⟩, ⟨.polynomial 43, [17, 76, 84, 14, 16, 77, 60], ⟨479, true, (102397/1000000)⟩⟩, ⟨.polynomial 14, [51, 74, 7, 103, 99, 81, 71], ⟨178, true, (121593/1000000)⟩⟩, ⟨.polynomial 16, [111, 7, 97, 100, 36, 8, 64], ⟨46, true, (109739/1000000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (109739/1000000)⟩, ⟨178, true, (121593/1000000)⟩, ⟨479, true, (102397/1000000)⟩, ⟨47, true, (97899/500000)⟩, ⟨16, true, (4019/25000)⟩, ⟨136, true, (54063/500000)⟩, ⟨789, true, (117657/1000000)⟩, ⟨589, true, (28429/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨46, true, (109739/1000000)⟩, ⟨178, true, (121593/1000000)⟩, ⟨479, true, (102397/1000000)⟩, ⟨47, true, (97899/500000)⟩, ⟨16, true, (4019/25000)⟩, ⟨136, true, (54063/500000)⟩, ⟨789, true, (117657/1000000)⟩, ⟨589, true, (28429/250000)⟩, ⟨489, true, (22153/200000)⟩, ⟨127, true, (5979/50000)⟩, ⟨45, true, (229799/1000000)⟩, ⟨148, true, (37131/200000)⟩, ⟨239, true, (34327/125000)⟩, ⟨145, true, (157607/500000)⟩, ⟨347, true, (154671/500000)⟩, ⟨234, true, (75493/250000)⟩, ⟨457, true, (64607/500000)⟩, ⟨678, true, (49157/500000)⟩, ⟨78, true, (360963/1000000)⟩, ⟨67, true, (2251/15625)⟩, ⟨347, false, (281707/500000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨467, true, (61671/500000)⟩, ⟨378, false, (577921/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 17, 20, 22, 25, 26, 27, 28, 29, 32, 35, 36, 41, 44, 47, 49, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [0, 70, 50], ⟨48, true, (295739/1000000)⟩⟩, ⟨.polynomial 19, [4, 70, 3], ⟨49, true, (78239/200000)⟩⟩, ⟨.polynomial 20, [6, 72, 48], ⟨18, true, (8669/25000)⟩⟩, ⟨.polynomial 22, [66, 12, 52], ⟨125, true, (15279/50000)⟩⟩, ⟨.polynomial 44, [55, 6, 49], ⟨149, true, (288397/1000000)⟩⟩, ⟨.polynomial 24, [6, 50, 11], ⟨189, true, (1329/4000)⟩⟩, ⟨.polynomial 26, [21], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 28, [20], ⟨134, false, (342393/500000)⟩⟩]
def state10 : List Endpoint := [⟨134, false, (342393/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨189, true, (1329/4000)⟩, ⟨149, true, (288397/1000000)⟩, ⟨125, true, (15279/50000)⟩, ⟨18, true, (8669/25000)⟩, ⟨49, true, (78239/200000)⟩, ⟨48, true, (295739/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 58, 78, 8, 88, 23, 75], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 58, 81, 83, 8, 62, 20], ⟨478, true, (4207/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 56, 80, 14, 20, 23, 63], ⟨456, true, (6867/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [50, 57, 81, 15, 9, 6, 19], ⟨469, true, (167339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [51, 58, 82, 16, 80, 6], ⟨689, true, (507/4000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [38, 57, 82, 32, 81, 0], ⟨789, true, (58851/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [52, 0, 83, 32, 52], ⟨78, false, (665793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [52, 75, 80, 6, 24, 43, 66], ⟨167, true, (105493/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (105493/1000000)⟩, ⟨78, false, (665793/1000000)⟩, ⟨789, true, (58851/500000)⟩, ⟨689, true, (507/4000)⟩, ⟨469, true, (167339/1000000)⟩, ⟨456, true, (6867/50000)⟩, ⟨478, true, (4207/31250)⟩, ⟨236, true, (118809/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 66, 78, 81, 37, 19, 34], ⟨67, true, (162521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [37, 39, 74, 77, 97, 96, 38], ⟨26, true, (5407/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [38, 40, 75, 78, 11, 84, 27], ⟨126, true, (105523/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [50, 65, 75, 24, 33, 70, 9], ⟨467, true, (128681/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [43, 37, 76, 77, 46, 92, 17], ⟨16, true, (165477/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [51, 70, 72, 37, 87, 17], ⟨127, true, (119589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [52, 71, 73, 38, 55, 14], ⟨347, false, (269473/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 68, 25, 74, 22, 20, 91], ⟨78, true, (370119/1000000)⟩⟩]
def state12 : List Endpoint := [⟨78, true, (370119/1000000)⟩, ⟨347, false, (269473/500000)⟩, ⟨127, true, (119589/1000000)⟩, ⟨16, true, (165477/1000000)⟩, ⟨467, true, (128681/1000000)⟩, ⟨126, true, (105523/500000)⟩, ⟨26, true, (5407/50000)⟩, ⟨67, true, (162521/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [53, 69, 26, 75, 39, 17, 36], ⟨237, true, (284023/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [54, 70, 27, 76, 75, 71, 12], ⟨678, true, (24631/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [50, 70, 71, 10, 39, 15, 78], ⟨457, true, (27251/200000)⟩⟩, ⟨.polynomial 30, [6, 97, 73], ⟨18, true, (351477/1000000)⟩⟩, ⟨.polynomial 31, [19, 93, 88], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 32, [92, 7, 78], ⟨125, true, (305589/1000000)⟩⟩, ⟨.polynomial 45, [11, 92, 76], ⟨128, true, (198523/500000)⟩⟩, ⟨.polynomial 33, [91, 88, 11], ⟨347, true, (314681/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (314681/1000000)⟩, ⟨128, true, (198523/500000)⟩, ⟨125, true, (305589/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨18, true, (351477/1000000)⟩, ⟨457, true, (27251/200000)⟩, ⟨678, true, (24631/250000)⟩, ⟨237, true, (284023/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (314681/1000000)⟩, ⟨128, true, (198523/500000)⟩, ⟨125, true, (305589/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨18, true, (351477/1000000)⟩, ⟨457, true, (27251/200000)⟩, ⟨678, true, (24631/250000)⟩, ⟨237, true, (284023/1000000)⟩, ⟨78, true, (370119/1000000)⟩, ⟨347, false, (269473/500000)⟩, ⟨16, true, (165477/1000000)⟩, ⟨467, true, (128681/1000000)⟩, ⟨26, true, (5407/50000)⟩, ⟨67, true, (162521/1000000)⟩, ⟨167, true, (105493/1000000)⟩, ⟨78, false, (665793/1000000)⟩, ⟨469, true, (167339/1000000)⟩, ⟨134, false, (342393/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨149, true, (288397/1000000)⟩, ⟨48, true, (295739/1000000)⟩, ⟨589, true, (28429/250000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 20, 24, 25, 27, 31, 39, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [58, 53, 16], ⟨349, true, (353339/1000000)⟩⟩, ⟨.polynomial 36, [6, 50, 48], ⟨145, true, (64451/200000)⟩⟩, ⟨.polynomial 37, [16, 45, 44], ⟨169, true, (291493/1000000)⟩⟩, ⟨.polynomial 39, [6, 29, 21, 2, 20], ⟨239, true, (153817/500000)⟩⟩, ⟨.polynomial 3, [68, 55, 66, 2, 39], ⟨148, true, (94251/500000)⟩⟩, ⟨.polynomial 4, [79, 3, 78, 64, 36], ⟨45, true, (117027/500000)⟩⟩, ⟨.polynomial 5, [70, 53, 8, 55, 35], ⟨127, true, (119591/1000000)⟩⟩, ⟨.polynomial 7, [27, 28, 73, 58, 46], ⟨489, true, (22401/200000)⟩⟩]
def state14 : List Endpoint := [⟨489, true, (22401/200000)⟩, ⟨127, true, (119591/1000000)⟩, ⟨45, true, (117027/500000)⟩, ⟨148, true, (94251/500000)⟩, ⟨239, true, (153817/500000)⟩, ⟨169, true, (291493/1000000)⟩, ⟨145, true, (64451/200000)⟩, ⟨349, true, (353339/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 9, [79, 0, 74, 58, 49], ⟨589, true, (7133/62500)⟩⟩, ⟨.polynomial 46, [6, 74, 62, 10, 35, 69, 42], ⟨136, true, (109247/1000000)⟩⟩, ⟨.polynomial 13, [84, 59, 83, 10, 35, 15, 41], ⟨47, true, (199739/1000000)⟩⟩, ⟨.polynomial 43, [11, 57, 63, 9, 10, 58, 42], ⟨479, true, (6567/62500)⟩⟩, ⟨.polynomial 47, [31, 66, 38, 60, 11, 56, 29], ⟨689, true, (5339/40000)⟩⟩, ⟨.polynomial 48, [16, 10, 77, 66, 31, 29, 30], ⟨269, true, (131091/500000)⟩⟩, ⟨.polynomial 16, [91, 1, 77, 80, 26, 6, 47], ⟨46, true, (55961/500000)⟩⟩, ⟨.polynomial 18, [0, 83, 63], ⟨48, true, (148961/500000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (148961/500000)⟩, ⟨46, true, (55961/500000)⟩, ⟨269, true, (131091/500000)⟩, ⟨689, true, (5339/40000)⟩, ⟨479, true, (6567/62500)⟩, ⟨47, true, (199739/1000000)⟩, ⟨136, true, (109247/1000000)⟩, ⟨589, true, (7133/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [5, 83, 4], ⟨49, true, (397811/1000000)⟩⟩, ⟨.polynomial 22, [78, 10, 64], ⟨125, true, (305591/1000000)⟩⟩, ⟨.polynomial 44, [67, 6, 61], ⟨149, true, (4548/15625)⟩⟩, ⟨.polynomial 26, [22], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 28, [18], ⟨134, false, (135549/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 68, 91, 93, 5, 72, 16], ⟨478, true, (135333/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [60, 66, 90, 32, 16, 20, 73], ⟨456, true, (8671/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [61, 67, 91, 33, 6, 4, 15], ⟨469, true, (8471/50000)⟩⟩]
def state16 : List Endpoint := [⟨469, true, (8471/50000)⟩, ⟨456, true, (8671/62500)⟩, ⟨478, true, (135333/1000000)⟩, ⟨134, false, (135549/200000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨149, true, (4548/15625)⟩, ⟨125, true, (305591/1000000)⟩, ⟨49, true, (397811/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [48, 66, 91, 37, 90, 11], ⟨789, true, (59333/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [40, 31, 93, 38, 103, 32, 90], ⟨236, true, (59841/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [63, 1, 93, 34, 63], ⟨78, false, (664829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 85, 90, 1, 20, 54, 76], ⟨167, true, (21099/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [62, 76, 88, 91, 50, 17, 36], ⟨67, true, (164367/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [62, 16, 15, 89, 105, 33, 98], ⟨16, true, (170317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [39, 41, 85, 88, 108, 107, 52], ⟨26, true, (27207/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 42, 86, 89, 11, 95, 24], ⟨126, true, (217689/1000000)⟩⟩]
def state17 : List Endpoint := [⟨126, true, (217689/1000000)⟩, ⟨26, true, (27207/250000)⟩, ⟨16, true, (170317/1000000)⟩, ⟨67, true, (164367/1000000)⟩, ⟨167, true, (21099/200000)⟩, ⟨78, false, (664829/1000000)⟩, ⟨236, true, (59841/500000)⟩, ⟨789, true, (59333/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨126, true, (217689/1000000)⟩, ⟨26, true, (27207/250000)⟩, ⟨16, true, (170317/1000000)⟩, ⟨67, true, (164367/1000000)⟩, ⟨167, true, (21099/200000)⟩, ⟨78, false, (664829/1000000)⟩, ⟨236, true, (59841/500000)⟩, ⟨469, true, (8471/50000)⟩, ⟨456, true, (8671/62500)⟩, ⟨478, true, (135333/1000000)⟩, ⟨134, false, (135549/200000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨149, true, (4548/15625)⟩, ⟨125, true, (305591/1000000)⟩, ⟨48, true, (148961/500000)⟩, ⟨689, true, (5339/40000)⟩, ⟨479, true, (6567/62500)⟩, ⟨136, true, (109247/1000000)⟩, ⟨589, true, (7133/62500)⟩, ⟨239, true, (153817/500000)⟩, ⟨145, true, (64451/200000)⟩, ⟨347, true, (314681/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨18, true, (351477/1000000)⟩, ⟨457, true, (27251/200000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 22, 23, 28, 30, 32, 35, 36, 37, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [31, 45, 55, 17, 21, 50, 9], ⟨467, true, (129581/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 49, 51, 25, 34, 11], ⟨347, false, (534189/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [31, 46, 18, 52, 16, 25, 68], ⟨78, true, (372653/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [32, 47, 19, 53, 25, 14, 22], ⟨237, true, (305271/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [33, 48, 20, 54, 53, 49, 19], ⟨678, true, (12453/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [31, 48, 49, 9, 25, 13, 56], ⟨457, true, (1101/8000)⟩⟩, ⟨.polynomial 30, [8, 74, 51], ⟨18, true, (356317/1000000)⟩⟩, ⟨.polynomial 31, [13, 70, 66], ⟨234, true, (152841/500000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (152841/500000)⟩, ⟨18, true, (356317/1000000)⟩, ⟨457, true, (1101/8000)⟩, ⟨678, true, (12453/125000)⟩, ⟨237, true, (305271/1000000)⟩, ⟨78, true, (372653/1000000)⟩, ⟨347, false, (534189/1000000)⟩, ⟨467, true, (129581/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [8, 69, 53], ⟨128, true, (403689/1000000)⟩⟩, ⟨.polynomial 33, [68, 65, 8], ⟨347, true, (315581/1000000)⟩⟩, ⟨.polynomial 34, [69, 64, 17], ⟨349, true, (17771/50000)⟩⟩, ⟨.polynomial 36, [5, 61, 59], ⟨145, true, (2589/8000)⟩⟩, ⟨.polynomial 37, [16, 56, 55], ⟨169, true, (58299/200000)⟩⟩, ⟨.polynomial 39, [5, 41, 24, 2, 23], ⟨239, true, (78421/250000)⟩⟩, ⟨.polynomial 3, [78, 66, 76, 2, 50], ⟨148, true, (2954/15625)⟩⟩, ⟨.polynomial 4, [89, 3, 88, 75, 47], ⟨45, true, (117441/500000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (117441/500000)⟩, ⟨148, true, (2954/15625)⟩, ⟨239, true, (78421/250000)⟩, ⟨169, true, (58299/200000)⟩, ⟨145, true, (2589/8000)⟩, ⟨349, true, (17771/50000)⟩, ⟨347, true, (315581/1000000)⟩, ⟨128, true, (403689/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [30, 34, 82, 68, 56], ⟨489, true, (28107/250000)⟩⟩, ⟨.polynomial 9, [88, 0, 83, 68, 59], ⟨589, true, (114269/1000000)⟩⟩, ⟨.polynomial 46, [5, 83, 72, 9, 46, 79, 52], ⟨136, true, (1718/15625)⟩⟩, ⟨.polynomial 13, [93, 69, 92, 9, 46, 13, 51], ⟨47, true, (100231/500000)⟩⟩, ⟨.polynomial 43, [10, 67, 73, 8, 9, 68, 52], ⟨479, true, (52767/500000)⟩⟩, ⟨.polynomial 47, [33, 76, 49, 70, 10, 66, 31], ⟨689, true, (67757/500000)⟩⟩, ⟨.polynomial 48, [14, 9, 86, 76, 33, 29, 32], ⟨269, true, (266919/1000000)⟩⟩, ⟨.polynomial 16, [100, 1, 86, 89, 24, 6, 57], ⟨46, true, (112437/1000000)⟩⟩]
def state20 : List Endpoint := [⟨46, true, (112437/1000000)⟩, ⟨269, true, (266919/1000000)⟩, ⟨689, true, (67757/500000)⟩, ⟨479, true, (52767/500000)⟩, ⟨47, true, (100231/500000)⟩, ⟨136, true, (1718/15625)⟩, ⟨589, true, (114269/1000000)⟩, ⟨489, true, (28107/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [0, 92, 73], ⟨48, true, (298437/1000000)⟩⟩, ⟨.polynomial 19, [5, 92, 4], ⟨49, true, (99749/250000)⟩⟩, ⟨.polynomial 49, [94, 64, 4], ⟨69, false, (647981/1000000)⟩⟩, ⟨.polynomial 50, [82, 81, 5], ⟨389, true, (160757/500000)⟩⟩, ⟨.polynomial 44, [78, 7, 72], ⟨149, true, (145767/500000)⟩⟩, ⟨.polynomial 26, [21], ⟨123, true, (152841/500000)⟩⟩, ⟨.polynomial 28, [18], ⟨134, false, (5411/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 79, 101, 103, 6, 83, 16], ⟨478, true, (135483/1000000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (135483/1000000)⟩, ⟨134, false, (5411/8000)⟩, ⟨123, true, (152841/500000)⟩, ⟨149, true, (145767/500000)⟩, ⟨389, true, (160757/500000)⟩, ⟨69, false, (647981/1000000)⟩, ⟨49, true, (99749/250000)⟩, ⟨48, true, (298437/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [71, 77, 100, 34, 16, 20, 84], ⟨456, true, (139007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [72, 78, 101, 35, 7, 4, 16], ⟨469, true, (84971/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [7, 77, 101, 37, 100, 12], ⟨789, true, (59527/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [40, 30, 103, 38, 113, 31, 100], ⟨236, true, (122693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [74, 1, 103, 33, 74], ⟨78, false, (664441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 86, 98, 100, 62, 17, 34], ⟨67, true, (82413/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 16, 15, 99, 114, 31, 107], ⟨16, true, (43297/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [37, 38, 95, 98, 117, 116, 64], ⟨26, true, (108969/1000000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (108969/1000000)⟩, ⟨16, true, (43297/250000)⟩, ⟨67, true, (82413/500000)⟩, ⟨78, false, (664441/1000000)⟩, ⟨236, true, (122693/1000000)⟩, ⟨789, true, (59527/500000)⟩, ⟨469, true, (84971/500000)⟩, ⟨456, true, (139007/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨26, true, (108969/1000000)⟩, ⟨16, true, (43297/250000)⟩, ⟨67, true, (82413/500000)⟩, ⟨78, false, (664441/1000000)⟩, ⟨236, true, (122693/1000000)⟩, ⟨469, true, (84971/500000)⟩, ⟨456, true, (139007/1000000)⟩, ⟨478, true, (135483/1000000)⟩, ⟨134, false, (5411/8000)⟩, ⟨123, true, (152841/500000)⟩, ⟨149, true, (145767/500000)⟩, ⟨389, true, (160757/500000)⟩, ⟨48, true, (298437/1000000)⟩, ⟨689, true, (67757/500000)⟩, ⟨479, true, (52767/500000)⟩, ⟨136, true, (1718/15625)⟩, ⟨589, true, (114269/1000000)⟩, ⟨239, true, (78421/250000)⟩, ⟨169, true, (58299/200000)⟩, ⟨145, true, (2589/8000)⟩, ⟨347, true, (315581/1000000)⟩, ⟨234, true, (152841/500000)⟩, ⟨18, true, (356317/1000000)⟩, ⟨457, true, (1101/8000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 21, 22, 26, 27, 28, 30, 32, 33, 34, 44, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [32, 46, 56, 15, 20, 51, 7], ⟨467, true, (129769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [32, 50, 52, 24, 35, 9], ⟨347, false, (533263/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [32, 47, 16, 53, 14, 24, 69], ⟨78, true, (373931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [33, 48, 17, 54, 24, 12, 20], ⟨237, true, (306991/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 49, 18, 55, 54, 50, 17], ⟨678, true, (49979/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [32, 49, 50, 29, 24, 11, 57], ⟨457, true, (137891/1000000)⟩⟩, ⟨.polynomial 30, [7, 75, 52], ⟨18, true, (89797/250000)⟩⟩, ⟨.polynomial 31, [11, 71, 67], ⟨234, true, (308693/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (308693/1000000)⟩, ⟨18, true, (89797/250000)⟩, ⟨457, true, (137891/1000000)⟩, ⟨678, true, (49979/500000)⟩, ⟨237, true, (306991/1000000)⟩, ⟨78, true, (373931/1000000)⟩, ⟨347, false, (533263/1000000)⟩, ⟨467, true, (129769/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [68, 65, 7], ⟨347, true, (315769/1000000)⟩⟩, ⟨.polynomial 34, [69, 64, 14], ⟨349, true, (177971/500000)⟩⟩, ⟨.polynomial 36, [4, 61, 59], ⟨145, true, (323891/1000000)⟩⟩, ⟨.polynomial 39, [3, 40, 20, 1, 19], ⟨239, true, (79133/250000)⟩⟩, ⟨.polynomial 3, [77, 65, 75, 1, 49], ⟨148, true, (47291/250000)⟩⟩, ⟨.polynomial 4, [88, 2, 87, 74, 46], ⟨45, true, (235043/1000000)⟩⟩, ⟨.polynomial 40, [90, 25, 81, 80, 49], ⟨38, true, (431/4000)⟩⟩, ⟨.polynomial 7, [27, 31, 82, 68, 56], ⟨489, true, (112543/1000000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (112543/1000000)⟩, ⟨38, true, (431/4000)⟩, ⟨45, true, (235043/1000000)⟩, ⟨148, true, (47291/250000)⟩, ⟨239, true, (79133/250000)⟩, ⟨145, true, (323891/1000000)⟩, ⟨349, true, (177971/500000)⟩, ⟨347, true, (315769/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [88, 0, 83, 68, 59], ⟨589, true, (114307/1000000)⟩⟩, ⟨.polynomial 41, [35, 2, 72, 10, 46, 86, 56], ⟨136, true, (13767/125000)⟩⟩, ⟨.polynomial 13, [93, 69, 92, 9, 46, 12, 51], ⟨47, true, (100303/500000)⟩⟩, ⟨.polynomial 43, [10, 67, 73, 8, 9, 68, 52], ⟨479, true, (105637/1000000)⟩⟩, ⟨.polynomial 47, [30, 76, 49, 70, 10, 66, 28], ⟨689, true, (33981/250000)⟩⟩, ⟨.polynomial 48, [13, 39, 86, 76, 30, 26, 29], ⟨269, true, (67303/250000)⟩⟩, ⟨.polynomial 16, [100, 1, 86, 89, 22, 6, 57], ⟨46, true, (3517/31250)⟩⟩, ⟨.polynomial 18, [0, 92, 73], ⟨48, true, (18659/62500)⟩⟩]
def state25 : List Endpoint := [⟨48, true, (18659/62500)⟩, ⟨46, true, (3517/31250)⟩, ⟨269, true, (67303/250000)⟩, ⟨689, true, (33981/250000)⟩, ⟨479, true, (105637/1000000)⟩, ⟨47, true, (100303/500000)⟩, ⟨136, true, (13767/125000)⟩, ⟨589, true, (114307/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [5, 92, 4], ⟨49, true, (399243/1000000)⟩⟩, ⟨.polynomial 49, [94, 64, 4], ⟨69, false, (647571/1000000)⟩⟩, ⟨.polynomial 50, [82, 81, 5], ⟨389, true, (80481/250000)⟩⟩, ⟨.polynomial 44, [78, 7, 72], ⟨149, true, (291637/1000000)⟩⟩, ⟨.polynomial 26, [20], ⟨123, true, (308693/1000000)⟩⟩, ⟨.polynomial 28, [18], ⟨134, false, (676109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 79, 101, 103, 6, 83, 17], ⟨478, true, (67757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [71, 77, 100, 32, 17, 20, 84], ⟨456, true, (6953/50000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (6953/50000)⟩, ⟨478, true, (67757/500000)⟩, ⟨134, false, (676109/1000000)⟩, ⟨123, true, (308693/1000000)⟩, ⟨149, true, (291637/1000000)⟩, ⟨389, true, (80481/250000)⟩, ⟨69, false, (647571/1000000)⟩, ⟨49, true, (399243/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [72, 78, 101, 33, 7, 4, 16], ⟨469, true, (21259/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [7, 77, 101, 35, 100, 12], ⟨789, true, (29797/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [37, 29, 103, 36, 113, 30, 100], ⟨236, true, (122951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [74, 1, 103, 32, 74], ⟨78, false, (664307/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 86, 98, 100, 62, 17, 33], ⟨67, true, (82513/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 16, 15, 99, 114, 30, 107], ⟨16, true, (87379/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [36, 37, 95, 98, 117, 116, 64], ⟨26, true, (108997/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [71, 85, 95, 21, 30, 90, 8], ⟨467, true, (129811/1000000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (129811/1000000)⟩, ⟨26, true, (108997/1000000)⟩, ⟨16, true, (87379/500000)⟩, ⟨67, true, (82513/500000)⟩, ⟨78, false, (664307/1000000)⟩, ⟨236, true, (122951/1000000)⟩, ⟨789, true, (29797/250000)⟩, ⟨469, true, (21259/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨467, true, (129811/1000000)⟩, ⟨26, true, (108997/1000000)⟩, ⟨16, true, (87379/500000)⟩, ⟨67, true, (82513/500000)⟩, ⟨78, false, (664307/1000000)⟩, ⟨236, true, (122951/1000000)⟩, ⟨469, true, (21259/125000)⟩, ⟨456, true, (6953/50000)⟩, ⟨134, false, (676109/1000000)⟩, ⟨123, true, (308693/1000000)⟩, ⟨149, true, (291637/1000000)⟩, ⟨389, true, (80481/250000)⟩, ⟨48, true, (18659/62500)⟩, ⟨689, true, (33981/250000)⟩, ⟨479, true, (105637/1000000)⟩, ⟨589, true, (114307/1000000)⟩, ⟨239, true, (79133/250000)⟩, ⟨145, true, (323891/1000000)⟩, ⟨234, true, (308693/1000000)⟩, ⟨18, true, (89797/250000)⟩, ⟨457, true, (137891/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 16, 19, 20, 23, 28, 29, 32, 33, 34, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [29, 47, 49, 20, 32, 8], ⟨347, false, (133271/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [29, 44, 15, 50, 13, 20, 66], ⟨78, true, (74909/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [30, 45, 16, 51, 20, 11, 18], ⟨237, true, (38747/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [31, 46, 17, 52, 51, 47, 16], ⟨678, true, (4001/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [29, 46, 47, 26, 21, 11, 54], ⟨457, true, (137943/1000000)⟩⟩, ⟨.polynomial 30, [7, 72, 49], ⟨18, true, (180379/500000)⟩⟩, ⟨.polynomial 31, [11, 68, 64], ⟨234, true, (308951/1000000)⟩⟩, ⟨.polynomial 33, [65, 62, 7], ⟨347, true, (315811/1000000)⟩⟩]
def state28 : List Endpoint := [⟨347, true, (315811/1000000)⟩, ⟨234, true, (308951/1000000)⟩, ⟨18, true, (180379/500000)⟩, ⟨457, true, (137943/1000000)⟩, ⟨678, true, (4001/40000)⟩, ⟨237, true, (38747/125000)⟩, ⟨78, true, (74909/200000)⟩, ⟨347, false, (133271/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [66, 61, 14], ⟨349, true, (44509/125000)⟩⟩, ⟨.polynomial 36, [4, 58, 56], ⟨145, true, (323943/1000000)⟩⟩, ⟨.polynomial 39, [3, 37, 19, 1, 18], ⟨239, true, (9951/31250)⟩⟩, ⟨.polynomial 3, [74, 62, 72, 1, 46], ⟨148, true, (37837/200000)⟩⟩, ⟨.polynomial 4, [85, 2, 84, 71, 43], ⟨45, true, (117537/500000)⟩⟩, ⟨.polynomial 40, [87, 24, 78, 77, 46], ⟨38, true, (53897/500000)⟩⟩, ⟨.polynomial 7, [26, 29, 79, 65, 53], ⟨489, true, (11257/100000)⟩⟩, ⟨.polynomial 9, [85, 0, 80, 65, 56], ⟨589, true, (28579/250000)⟩⟩]
def state29 : List Endpoint := [⟨589, true, (28579/250000)⟩, ⟨489, true, (11257/100000)⟩, ⟨38, true, (53897/500000)⟩, ⟨45, true, (117537/500000)⟩, ⟨148, true, (37837/200000)⟩, ⟨239, true, (9951/31250)⟩, ⟨145, true, (323943/1000000)⟩, ⟨349, true, (44509/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [37, 2, 69, 10, 43, 83, 53], ⟨136, true, (110317/1000000)⟩⟩, ⟨.polynomial 13, [90, 66, 89, 9, 43, 12, 48], ⟨47, true, (50159/250000)⟩⟩, ⟨.polynomial 43, [10, 64, 70, 8, 9, 65, 49], ⟨479, true, (105661/1000000)⟩⟩, ⟨.polynomial 47, [29, 73, 46, 67, 10, 63, 27], ⟨689, true, (13601/100000)⟩⟩, ⟨.polynomial 48, [13, 41, 83, 73, 29, 26, 28], ⟨269, true, (54049/200000)⟩⟩, ⟨.polynomial 16, [97, 1, 83, 86, 22, 6, 54], ⟨46, true, (112567/1000000)⟩⟩, ⟨.polynomial 18, [0, 89, 70], ⟨48, true, (298567/1000000)⟩⟩, ⟨.polynomial 19, [5, 89, 4], ⟨49, true, (399297/1000000)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (399297/1000000)⟩, ⟨48, true, (298567/1000000)⟩, ⟨46, true, (112567/1000000)⟩, ⟨269, true, (54049/200000)⟩, ⟨689, true, (13601/100000)⟩, ⟨479, true, (105661/1000000)⟩, ⟨47, true, (50159/250000)⟩, ⟨136, true, (110317/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [91, 61, 4], ⟨69, false, (129497/200000)⟩⟩, ⟨.polynomial 50, [79, 78, 5], ⟨389, true, (32201/100000)⟩⟩, ⟨.polynomial 44, [75, 7, 69], ⟨149, true, (291661/1000000)⟩⟩, ⟨.polynomial 26, [20], ⟨123, true, (308951/1000000)⟩⟩, ⟨.polynomial 28, [18], ⟨134, false, (676057/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 76, 98, 100, 6, 80, 17], ⟨478, true, (847/6250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 74, 97, 32, 17, 20, 81], ⟨456, true, (13907/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [69, 75, 98, 33, 7, 4, 16], ⟨469, true, (85051/500000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (85051/500000)⟩, ⟨456, true, (13907/100000)⟩, ⟨478, true, (847/6250)⟩, ⟨134, false, (676057/1000000)⟩, ⟨123, true, (308951/1000000)⟩, ⟨149, true, (291661/1000000)⟩, ⟨389, true, (32201/100000)⟩, ⟨69, false, (129497/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [7, 74, 98, 35, 97, 12], ⟨789, true, (7451/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [37, 29, 100, 36, 110, 30, 97], ⟨236, true, (987/8000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [71, 1, 100, 32, 71], ⟨78, false, (664279/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 83, 95, 97, 59, 17, 33], ⟨67, true, (165117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [69, 16, 15, 96, 111, 30, 104], ⟨16, true, (43889/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [36, 37, 92, 95, 114, 113, 61], ⟨26, true, (54501/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [68, 82, 92, 21, 30, 87, 8], ⟨467, true, (129829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 86, 88, 34, 71, 10], ⟨347, false, (533049/1000000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (533049/1000000)⟩, ⟨467, true, (129829/1000000)⟩, ⟨26, true, (54501/500000)⟩, ⟨16, true, (43889/250000)⟩, ⟨67, true, (165117/1000000)⟩, ⟨78, false, (664279/1000000)⟩, ⟨236, true, (987/8000)⟩, ⟨789, true, (7451/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨347, false, (533049/1000000)⟩, ⟨467, true, (129829/1000000)⟩, ⟨26, true, (54501/500000)⟩, ⟨16, true, (43889/250000)⟩, ⟨67, true, (165117/1000000)⟩, ⟨78, false, (664279/1000000)⟩, ⟨236, true, (987/8000)⟩, ⟨469, true, (85051/500000)⟩, ⟨456, true, (13907/100000)⟩, ⟨134, false, (676057/1000000)⟩, ⟨123, true, (308951/1000000)⟩, ⟨149, true, (291661/1000000)⟩, ⟨389, true, (32201/100000)⟩, ⟨48, true, (298567/1000000)⟩, ⟨689, true, (13601/100000)⟩, ⟨479, true, (105661/1000000)⟩, ⟨589, true, (28579/250000)⟩, ⟨239, true, (9951/31250)⟩, ⟨145, true, (323943/1000000)⟩, ⟨234, true, (308951/1000000)⟩, ⟨18, true, (180379/500000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 17, 20, 21, 24, 29, 30, 33, 34, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [28, 41, 15, 47, 13, 20, 63], ⟨78, true, (187427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [29, 42, 16, 48, 20, 11, 18], ⟨237, true, (155251/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [30, 43, 17, 49, 48, 44, 16], ⟨678, true, (100039/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [28, 43, 44, 25, 21, 11, 51], ⟨457, true, (137953/1000000)⟩⟩, ⟨.polynomial 30, [7, 69, 46], ⟨18, true, (90389/250000)⟩⟩, ⟨.polynomial 31, [11, 65, 61], ⟨234, true, (99/320)⟩⟩, ⟨.polynomial 33, [62, 59, 7], ⟨347, true, (315829/1000000)⟩⟩, ⟨.polynomial 34, [63, 58, 14], ⟨349, true, (178051/500000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (178051/500000)⟩, ⟨347, true, (315829/1000000)⟩, ⟨234, true, (99/320)⟩, ⟨18, true, (90389/250000)⟩, ⟨457, true, (137953/1000000)⟩, ⟨678, true, (100039/1000000)⟩, ⟨237, true, (155251/500000)⟩, ⟨78, true, (187427/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [4, 55, 53], ⟨145, true, (323953/1000000)⟩⟩, ⟨.polynomial 39, [3, 36, 19, 1, 18], ⟨239, true, (15941/50000)⟩⟩, ⟨.polynomial 3, [71, 59, 69, 1, 43], ⟨148, true, (189189/1000000)⟩⟩, ⟨.polynomial 4, [82, 2, 81, 68, 41], ⟨45, true, (5877/25000)⟩⟩, ⟨.polynomial 40, [84, 24, 75, 74, 43], ⟨38, true, (107803/1000000)⟩⟩, ⟨.polynomial 7, [26, 29, 76, 62, 50], ⟨489, true, (1759/15625)⟩⟩, ⟨.polynomial 9, [82, 0, 77, 62, 53], ⟨589, true, (57159/500000)⟩⟩, ⟨.polynomial 41, [36, 2, 66, 10, 42, 80, 50], ⟨136, true, (22081/200000)⟩⟩]
def state34 : List Endpoint := [⟨136, true, (22081/200000)⟩, ⟨589, true, (57159/500000)⟩, ⟨489, true, (1759/15625)⟩, ⟨38, true, (107803/1000000)⟩, ⟨45, true, (5877/25000)⟩, ⟨148, true, (189189/1000000)⟩, ⟨239, true, (15941/50000)⟩, ⟨145, true, (323953/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [87, 63, 86, 9, 42, 12, 46], ⟨47, true, (40129/200000)⟩⟩, ⟨.polynomial 43, [10, 61, 67, 8, 9, 62, 47], ⟨479, true, (105667/1000000)⟩⟩, ⟨.polynomial 47, [29, 70, 45, 64, 10, 60, 27], ⟨689, true, (136027/1000000)⟩⟩, ⟨.polynomial 48, [13, 40, 80, 70, 29, 26, 28], ⟨269, true, (270527/1000000)⟩⟩, ⟨.polynomial 16, [94, 1, 80, 83, 22, 6, 51], ⟨46, true, (112571/1000000)⟩⟩, ⟨.polynomial 18, [0, 86, 67], ⟨48, true, (298571/1000000)⟩⟩, ⟨.polynomial 19, [5, 86, 4], ⟨49, true, (24957/62500)⟩⟩, ⟨.polynomial 49, [88, 58, 4], ⟨69, false, (161867/250000)⟩⟩]
def state35 : List Endpoint := [⟨69, false, (161867/250000)⟩, ⟨49, true, (24957/62500)⟩, ⟨48, true, (298571/1000000)⟩, ⟨46, true, (112571/1000000)⟩, ⟨269, true, (270527/1000000)⟩, ⟨689, true, (136027/1000000)⟩, ⟨479, true, (105667/1000000)⟩, ⟨47, true, (40129/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 50, [76, 75, 5], ⟨389, true, (322027/1000000)⟩⟩, ⟨.polynomial 44, [72, 7, 66], ⟨149, true, (291667/1000000)⟩⟩, ⟨.polynomial 26, [20], ⟨123, true, (99/320)⟩⟩, ⟨.polynomial 28, [18], ⟨134, false, (676047/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 73, 95, 97, 6, 77, 17], ⟨478, true, (135521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 71, 94, 32, 17, 20, 78], ⟨456, true, (2173/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [66, 72, 95, 33, 7, 4, 16], ⟨469, true, (170109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [7, 71, 95, 35, 94, 12], ⟨789, true, (59611/500000)⟩⟩]
def state36 : List Endpoint := [⟨789, true, (59611/500000)⟩, ⟨469, true, (170109/1000000)⟩, ⟨456, true, (2173/15625)⟩, ⟨478, true, (135521/1000000)⟩, ⟨134, false, (676047/1000000)⟩, ⟨123, true, (99/320)⟩, ⟨149, true, (291667/1000000)⟩, ⟨389, true, (322027/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨789, true, (59611/500000)⟩, ⟨469, true, (170109/1000000)⟩, ⟨456, true, (2173/15625)⟩, ⟨478, true, (135521/1000000)⟩, ⟨134, false, (676047/1000000)⟩, ⟨123, true, (99/320)⟩, ⟨149, true, (291667/1000000)⟩, ⟨389, true, (322027/1000000)⟩, ⟨48, true, (298571/1000000)⟩, ⟨269, true, (270527/1000000)⟩, ⟨689, true, (136027/1000000)⟩, ⟨479, true, (105667/1000000)⟩, ⟨47, true, (40129/200000)⟩, ⟨136, true, (22081/200000)⟩, ⟨589, true, (57159/500000)⟩, ⟨239, true, (15941/50000)⟩, ⟨145, true, (323953/1000000)⟩, ⟨347, true, (315829/1000000)⟩, ⟨234, true, (99/320)⟩, ⟨18, true, (90389/250000)⟩, ⟨678, true, (100039/1000000)⟩, ⟨237, true, (155251/500000)⟩, ⟨78, true, (187427/500000)⟩, ⟨347, false, (533049/1000000)⟩, ⟨467, true, (129829/1000000)⟩, ⟨67, true, (165117/1000000)⟩, ⟨78, false, (664279/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 36, 37, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 20, 67, 25, 75, 21, 64], ⟨236, true, (2469/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [41, 1, 67, 23, 41], ⟨78, false, (664273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 51, 62, 64, 32, 14, 24], ⟨67, true, (82581/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 13, 12, 63, 76, 22, 71], ⟨16, true, (10993/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [27, 28, 60, 63, 79, 78, 34], ⟨26, true, (109003/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [40, 50, 60, 18, 22, 55, 8], ⟨467, true, (129837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [40, 50, 17, 56, 14, 25, 71], ⟨78, true, (187503/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [41, 51, 18, 57, 25, 12, 22], ⟨237, true, (7773/25000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (7773/25000)⟩, ⟨78, true, (187503/500000)⟩, ⟨467, true, (129837/1000000)⟩, ⟨26, true, (109003/1000000)⟩, ⟨16, true, (10993/62500)⟩, ⟨67, true, (82581/500000)⟩, ⟨78, false, (664273/1000000)⟩, ⟨236, true, (2469/20000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [42, 52, 19, 58, 57, 53, 18], ⟨678, true, (50021/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [40, 52, 53, 37, 25, 11, 60], ⟨457, true, (27591/200000)⟩⟩, ⟨.polynomial 30, [6, 77, 55], ⟨18, true, (11309/31250)⟩⟩, ⟨.polynomial 31, [10, 73, 70], ⟨234, true, (6189/20000)⟩⟩, ⟨.polynomial 33, [71, 68, 6], ⟨347, true, (315837/1000000)⟩⟩, ⟨.polynomial 34, [72, 67, 14], ⟨349, true, (356109/1000000)⟩⟩, ⟨.polynomial 36, [4, 64, 62], ⟨145, true, (64791/200000)⟩⟩, ⟨.polynomial 39, [3, 48, 20, 1, 19], ⟨239, true, (319089/1000000)⟩⟩]
def state38 : List Endpoint := [⟨239, true, (319089/1000000)⟩, ⟨145, true, (64791/200000)⟩, ⟨349, true, (356109/1000000)⟩, ⟨347, true, (315837/1000000)⟩, ⟨234, true, (6189/20000)⟩, ⟨18, true, (11309/31250)⟩, ⟨457, true, (27591/200000)⟩, ⟨678, true, (50021/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 40, [88, 23, 81, 80, 53], ⟨38, true, (21561/200000)⟩⟩, ⟨.polynomial 7, [25, 31, 82, 69, 59], ⟨489, true, (56289/500000)⟩⟩, ⟨.polynomial 41, [45, 1, 72, 7, 51, 85, 58], ⟨136, true, (110441/1000000)⟩⟩, ⟨.polynomial 13, [90, 69, 89, 6, 51, 9, 55], ⟨47, true, (25081/125000)⟩⟩, ⟨.polynomial 43, [7, 67, 73, 5, 6, 68, 56], ⟨479, true, (105669/1000000)⟩⟩, ⟨.polynomial 47, [27, 76, 54, 70, 7, 66, 25], ⟨689, true, (136031/1000000)⟩⟩, ⟨.polynomial 48, [10, 49, 85, 76, 27, 23, 26], ⟨269, true, (270673/1000000)⟩⟩, ⟨.polynomial 16, [97, 1, 85, 88, 18, 5, 60], ⟨46, true, (28143/250000)⟩⟩]
def state39 : List Endpoint := [⟨46, true, (28143/250000)⟩, ⟨269, true, (270673/1000000)⟩, ⟨689, true, (136031/1000000)⟩, ⟨479, true, (105669/1000000)⟩, ⟨47, true, (25081/125000)⟩, ⟨136, true, (110441/1000000)⟩, ⟨489, true, (56289/500000)⟩, ⟨38, true, (21561/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨46, true, (28143/250000)⟩, ⟨269, true, (270673/1000000)⟩, ⟨689, true, (136031/1000000)⟩, ⟨479, true, (105669/1000000)⟩, ⟨47, true, (25081/125000)⟩, ⟨136, true, (110441/1000000)⟩, ⟨489, true, (56289/500000)⟩, ⟨38, true, (21561/200000)⟩, ⟨239, true, (319089/1000000)⟩, ⟨145, true, (64791/200000)⟩, ⟨347, true, (315837/1000000)⟩, ⟨234, true, (6189/20000)⟩, ⟨18, true, (11309/31250)⟩, ⟨457, true, (27591/200000)⟩, ⟨678, true, (50021/500000)⟩, ⟨237, true, (7773/25000)⟩, ⟨78, true, (187503/500000)⟩, ⟨26, true, (109003/1000000)⟩, ⟨16, true, (10993/62500)⟩, ⟨67, true, (82581/500000)⟩, ⟨78, false, (664273/1000000)⟩, ⟨478, true, (135521/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 27, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 18, [0, 58, 42], ⟨48, true, (74643/250000)⟩⟩, ⟨.polynomial 19, [5, 58, 4], ⟨49, true, (399317/1000000)⟩⟩, ⟨.polynomial 49, [60, 36, 4], ⟨69, false, (80933/125000)⟩⟩, ⟨.polynomial 44, [46, 6, 40], ⟨149, true, (291669/1000000)⟩⟩, ⟨.polynomial 26, [15], ⟨123, true, (6189/20000)⟩⟩, ⟨.polynomial 28, [14], ⟨134, false, (135209/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [41, 44, 64, 24, 4, 2, 12], ⟨469, true, (170111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 43, 64, 26, 63, 9], ⟨789, true, (119223/1000000)⟩⟩]
def state40 : List Endpoint := [⟨789, true, (119223/1000000)⟩, ⟨469, true, (170111/1000000)⟩, ⟨134, false, (135209/200000)⟩, ⟨123, true, (6189/20000)⟩, ⟨149, true, (291669/1000000)⟩, ⟨69, false, (80933/125000)⟩, ⟨49, true, (399317/1000000)⟩, ⟨48, true, (74643/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [28, 22, 66, 27, 73, 23, 63], ⟨236, true, (123509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [43, 1, 66, 25, 43], ⟨78, false, (41517/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [43, 60, 63, 1, 34, 58, 19], ⟨156, true, (340603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [43, 53, 62, 64, 36, 15, 27], ⟨67, true, (165183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [43, 14, 13, 63, 75, 24, 71], ⟨16, true, (44009/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [42, 51, 59, 18, 23, 56, 34], ⟨467, true, (1623/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [42, 51, 17, 57, 13, 26, 70], ⟨78, true, (375069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [43, 52, 18, 58, 26, 10, 23], ⟨237, true, (311027/1000000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (311027/1000000)⟩, ⟨78, true, (375069/1000000)⟩, ⟨467, true, (1623/12500)⟩, ⟨16, true, (44009/250000)⟩, ⟨67, true, (165183/1000000)⟩, ⟨156, true, (340603/1000000)⟩, ⟨78, false, (41517/62500)⟩, ⟨236, true, (123509/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 53, 19, 59, 58, 54, 18], ⟨678, true, (100043/1000000)⟩⟩, ⟨.polynomial 30, [4, 75, 55], ⟨18, true, (90509/250000)⟩⟩, ⟨.polynomial 31, [9, 71, 68], ⟨234, true, (309509/1000000)⟩⟩, ⟨.polynomial 33, [69, 66, 5], ⟨347, true, (987/3125)⟩⟩, ⟨.polynomial 34, [70, 65, 13], ⟨349, true, (356111/1000000)⟩⟩, ⟨.polynomial 39, [2, 48, 16, 0, 15], ⟨239, true, (7979/25000)⟩⟩, ⟨.polynomial 41, [44, 29, 67, 4, 49, 80, 56], ⟨136, true, (13807/125000)⟩⟩, ⟨.polynomial 13, [85, 66, 84, 3, 49, 36, 53], ⟨47, true, (200649/1000000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (200649/1000000)⟩, ⟨136, true, (13807/125000)⟩, ⟨239, true, (7979/25000)⟩, ⟨349, true, (356111/1000000)⟩, ⟨347, true, (987/3125)⟩, ⟨234, true, (309509/1000000)⟩, ⟨18, true, (90509/250000)⟩, ⟨678, true, (100043/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨47, true, (200649/1000000)⟩, ⟨136, true, (13807/125000)⟩, ⟨239, true, (7979/25000)⟩, ⟨349, true, (356111/1000000)⟩, ⟨347, true, (987/3125)⟩, ⟨234, true, (309509/1000000)⟩, ⟨18, true, (90509/250000)⟩, ⟨678, true, (100043/1000000)⟩, ⟨237, true, (311027/1000000)⟩, ⟨78, true, (375069/1000000)⟩, ⟨16, true, (44009/250000)⟩, ⟨67, true, (165183/1000000)⟩, ⟨156, true, (340603/1000000)⟩, ⟨78, false, (41517/62500)⟩, ⟨469, true, (170111/1000000)⟩, ⟨134, false, (135209/200000)⟩, ⟨123, true, (6189/20000)⟩, ⟨149, true, (291669/1000000)⟩, ⟨489, true, (56289/500000)⟩, ⟨145, true, (64791/200000)⟩, ⟨26, true, (109003/1000000)⟩, ⟨478, true, (135521/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨27, true, (117057/1000000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 30, 33, 41, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [4, 35, 39, 19, 3, 36, 28], ⟨479, true, (10567/100000)⟩⟩, ⟨.polynomial 47, [18, 42, 26, 38, 4, 34, 16], ⟨689, true, (4251/31250)⟩⟩, ⟨.polynomial 48, [7, 24, 50, 42, 18, 16, 17], ⟨269, true, (270719/1000000)⟩⟩, ⟨.polynomial 16, [59, 1, 50, 53, 23, 21, 32], ⟨46, true, (112573/1000000)⟩⟩, ⟨.polynomial 18, [0, 56, 41], ⟨48, true, (298573/1000000)⟩⟩, ⟨.polynomial 19, [5, 56, 4], ⟨49, true, (399319/1000000)⟩⟩, ⟨.polynomial 44, [44, 5, 38], ⟨149, true, (29167/100000)⟩⟩, ⟨.polynomial 26, [12], ⟨123, true, (309509/1000000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (309509/1000000)⟩, ⟨149, true, (29167/100000)⟩, ⟨49, true, (399319/1000000)⟩, ⟨48, true, (298573/1000000)⟩, ⟨46, true, (112573/1000000)⟩, ⟨269, true, (270719/1000000)⟩, ⟨689, true, (4251/31250)⟩, ⟨479, true, (10567/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [39, 41, 60, 18, 2, 1, 26], ⟨469, true, (2658/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [22, 16, 61, 20, 66, 17, 58], ⟨236, true, (30881/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 47, 55, 57, 34, 10, 19], ⟨67, true, (20649/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 9, 8, 56, 66, 17, 64], ⟨16, true, (5503/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [39, 45, 53, 13, 16, 50, 33], ⟨467, true, (129841/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [39, 45, 12, 51, 18, 5, 15], ⟨237, true, (19443/62500)⟩⟩, ⟨.polynomial 30, [2, 66, 47], ⟨18, true, (22631/62500)⟩⟩, ⟨.polynomial 31, [5, 62, 59], ⟨234, true, (77381/250000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (77381/250000)⟩, ⟨18, true, (22631/62500)⟩, ⟨237, true, (19443/62500)⟩, ⟨467, true, (129841/1000000)⟩, ⟨16, true, (5503/31250)⟩, ⟨67, true, (20649/125000)⟩, ⟨236, true, (30881/250000)⟩, ⟨469, true, (2658/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [60, 56, 7], ⟨349, true, (22257/62500)⟩⟩, ⟨.polynomial 39, [1, 42, 9, 0, 32], ⟨239, true, (319199/1000000)⟩⟩, ⟨.polynomial 51, [2, 41, 66, 60, 10, 5, 33], ⟨267, true, (33429/200000)⟩⟩, ⟨.polynomial 47, [12, 60, 44, 56, 2, 52, 34], ⟨689, true, (136033/1000000)⟩⟩, ⟨.polynomial 48, [4, 42, 68, 60, 12, 11, 35], ⟨269, true, (270741/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨123, true, (77381/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [35, 29, 74, 11, 79, 8, 71], ⟨236, true, (30883/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [52, 3, 2, 68, 78, 8, 76], ⟨16, true, (176121/1000000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (176121/1000000)⟩, ⟨236, true, (30883/250000)⟩, ⟨123, true, (77381/250000)⟩, ⟨269, true, (270741/1000000)⟩, ⟨689, true, (136033/1000000)⟩, ⟨267, true, (33429/200000)⟩, ⟨239, true, (319199/1000000)⟩, ⟨349, true, (22257/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨16, true, (176121/1000000)⟩, ⟨236, true, (30883/250000)⟩, ⟨123, true, (77381/250000)⟩, ⟨267, true, (33429/200000)⟩, ⟨239, true, (319199/1000000)⟩, ⟨234, true, (77381/250000)⟩, ⟨18, true, (22631/62500)⟩, ⟨149, true, (29167/100000)⟩, ⟨48, true, (298573/1000000)⟩, ⟨46, true, (112573/1000000)⟩, ⟨479, true, (10567/100000)⟩, ⟨156, true, (340603/1000000)⟩, ⟨134, false, (135209/200000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 5, 6, 8, 9, 17, 19, 20, 23, 36, 39, 50, 56, 58, 59, 60, 61, 62, 63, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [13, 14, 10, 19, 5, 2, 4], ⟨237, true, (311107/1000000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (311107/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-22631/62500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-77381/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((135209/200000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-30883/250000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-176121/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-340603/1000000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-311107/1000000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-33429/200000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-112573/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-298573/1000000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-29167/100000),[])]
def factor34 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]),(-1,[3])]
def factor42 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (22631/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((22631/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (77381/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((77381/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (135209/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((135209/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (30883/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((30883/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (176121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((176121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (340603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((340603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (311107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((311107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (33429/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((33429/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (112573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((112573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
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
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (298573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((298573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (29167/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((29167/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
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
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12587/100000),(115357/250000)), ((62149/500000),(209833/500000)), ((531991/1000000),(862749/1000000)), ((532459/1000000),(40173/50000)), ((531991/1000000),(862749/1000000)), ((532459/1000000),(874069/1000000)), ((94639/200000),(861817/1000000)), ((26743/125000),(71311/125000)), ((88667/500000),(560943/1000000)), ((624991/1000000),(857443/1000000)), ((31721/40000),1), ((12587/100000),(486609/1000000)), ((62149/500000),(544237/1000000)), ((823661/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(130839/250000)), ((529671/1000000),(220/251)), ((441819/1000000),(845153/1000000)), ((529671/1000000),(220/251)), ((485601/1000000),(220/251)), ((214093/1000000),(220/251)), ((31/251),(719071/1000000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((79179/100000),1), ((31/251),(558181/1000000)), ((31/251),(558181/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(79179/100000)⟩, ⟨0,13,true,(163501/200000)⟩, ⟨1,5,true,(485601/1000000)⟩, ⟨2,12,false,(558181/1000000)⟩, ⟨3,1,false,(130839/250000)⟩, ⟨4,3,true,(441819/1000000)⟩, ⟨4,11,false,(558181/1000000)⟩, ⟨5,3,false,(845153/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(10431/20000)), ((529671/1000000),(220/251)), ((441819/1000000),(845153/1000000)), ((529671/1000000),(220/251)), ((485601/1000000),(220/251)), ((313343/1000000),(220/251)), ((101929/500000),(686287/1000000)), ((31/251),(161721/250000)), ((550279/1000000),(220/251)), ((79179/100000),1), ((31/251),(558181/1000000)), ((31/251),(558181/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨6,7,true,(32811/200000)⟩, ⟨7,6,true,(29237/125000)⟩, ⟨8,7,false,(693777/1000000)⟩, ⟨9,1,false,(10431/20000)⟩, ⟨10,6,true,(313343/1000000)⟩, ⟨11,9,true,(550279/1000000)⟩, ⟨12,7,false,(686287/1000000)⟩, ⟨13,7,true,(101929/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(10431/20000)), ((529671/1000000),(871129/1000000)), ((441819/1000000),(845153/1000000)), ((529671/1000000),(871129/1000000)), ((485601/1000000),(437803/500000)), ((222481/500000),(220/251)), ((101929/500000),(619959/1000000)), ((1039/6250),(304167/500000)), ((550279/1000000),(220/251)), ((79179/100000),1), ((31/251),(558181/1000000)), ((123653/1000000),(558181/1000000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(1039/6250)⟩, ⟨15,6,true,(222481/500000)⟩, ⟨15,7,false,(619959/1000000)⟩, ⟨16,8,false,(304167/500000)⟩, ⟨17,2,false,(871129/1000000)⟩, ⟨18,4,false,(871129/1000000)⟩, ⟨19,5,false,(437803/500000)⟩, ⟨20,12,true,(123653/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(11673/25000)), ((123653/1000000),(449903/1000000)), ((529817/1000000),(871129/1000000)), ((132629/250000),(845153/1000000)), ((529817/1000000),(871129/1000000)), ((132629/250000),(437803/500000)), ((222481/500000),(220/251)), ((101929/500000),(619959/1000000)), ((1039/6250),(143117/250000)), ((550279/1000000),(220/251)), ((79179/100000),1), ((31/251),(558181/1000000)), ((123653/1000000),(558181/1000000)), ((163501/200000),1)]
def cutGroup3 : List Cut := [⟨21,1,true,(123653/1000000)⟩, ⟨22,0,false,(11673/25000)⟩, ⟨22,4,true,(529817/1000000)⟩, ⟨23,1,false,(449903/1000000)⟩, ⟨23,3,true,(132629/250000)⟩, ⟨24,8,false,(143117/250000)⟩, ⟨25,5,true,(132629/250000)⟩, ⟨26,2,true,(529817/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62209/500000),(11673/25000)), ((123803/1000000),(449903/1000000)), ((529817/1000000),(871129/1000000)), ((132629/250000),(845153/1000000)), ((529817/1000000),(871129/1000000)), ((132629/250000),(437803/500000)), ((222481/500000),(220/251)), ((101929/500000),(619959/1000000)), ((1039/6250),(143117/250000)), ((550279/1000000),(220/251)), ((396017/500000),1), ((124443/1000000),(27329/50000)), ((123803/1000000),(138121/250000)), ((204477/250000),1)]
def cutGroup4 : List Cut := [⟨27,0,true,(62209/500000)⟩, ⟨28,1,true,(123803/1000000)⟩, ⟨29,11,false,(27329/50000)⟩, ⟨0,10,true,(396017/500000)⟩, ⟨0,13,true,(204477/250000)⟩, ⟨2,12,false,(138121/250000)⟩, ⟨30,12,true,(123803/1000000)⟩, ⟨31,11,true,(124443/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62209/500000),(11673/25000)), ((123803/1000000),(449903/1000000)), ((529817/1000000),(870961/1000000)), ((132629/250000),(402597/500000)), ((529817/1000000),(871129/1000000)), ((132629/250000),(875557/1000000)), ((222481/500000),(863387/1000000)), ((101929/500000),(619959/1000000)), ((1039/6250),(143117/250000)), ((550279/1000000),(431131/500000)), ((396017/500000),1), ((124443/1000000),(131683/250000)), ((123803/1000000),(138121/250000)), ((411093/500000),1)]
def cutGroup5 : List Cut := [⟨4,11,false,(131683/250000)⟩, ⟨32,2,false,(870961/1000000)⟩, ⟨5,3,false,(402597/500000)⟩, ⟨33,13,true,(411093/500000)⟩, ⟨34,5,false,(875557/1000000)⟩, ⟨35,6,false,(863387/1000000)⟩, ⟨36,9,false,(875557/1000000)⟩, ⟨37,9,false,(431131/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124471/1000000),(11673/25000)), ((123803/1000000),(449903/1000000)), ((529817/1000000),(870961/1000000)), ((132629/250000),(402597/500000)), ((529817/1000000),(870961/1000000)), ((132629/250000),(875557/1000000)), ((468919/1000000),(863387/1000000)), ((211009/1000000),(573511/1000000)), ((35357/200000),(143117/250000)), ((155879/250000),(431131/500000)), ((396017/500000),1), ((124471/1000000),(131683/250000)), ((123803/1000000),(138121/250000)), ((411093/500000),1)]
def cutGroup6 : List Cut := [⟨11,9,true,(155879/250000)⟩, ⟨13,7,true,(211009/1000000)⟩, ⟨14,8,true,(35357/200000)⟩, ⟨15,6,true,(468919/1000000)⟩, ⟨15,7,false,(573511/1000000)⟩, ⟨38,4,false,(870961/1000000)⟩, ⟨39,0,true,(124471/1000000)⟩, ⟨40,11,true,(124471/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124471/1000000),(461887/1000000)), ((31009/250000),(449903/1000000)), ((529817/1000000),(863381/1000000)), ((132629/250000),(402597/500000)), ((530647/1000000),(863381/1000000)), ((132629/250000),(874253/1000000)), ((468919/1000000),(863387/1000000)), ((211009/1000000),(573511/1000000)), ((35357/200000),(143117/250000)), ((155879/250000),(431131/500000)), ((396017/500000),1), ((124471/1000000),(131683/250000)), ((31009/250000),(138121/250000)), ((411093/500000),1)]
def cutGroup7 : List Cut := [⟨17,2,false,(863381/1000000)⟩, ⟨18,4,false,(863381/1000000)⟩, ⟨19,5,false,(874253/1000000)⟩, ⟨20,12,true,(31009/250000)⟩, ⟨21,1,true,(31009/250000)⟩, ⟨41,4,true,(132629/250000)⟩, ⟨22,0,false,(461887/1000000)⟩, ⟨22,4,true,(530647/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((125787/1000000),(461887/1000000)), ((62127/500000),(105313/250000)), ((530647/1000000),(863381/1000000)), ((531991/1000000),(402597/500000)), ((530647/1000000),(863381/1000000)), ((531991/1000000),(874253/1000000)), ((468919/1000000),(863387/1000000)), ((211009/1000000),(573511/1000000)), ((35357/200000),(141931/250000)), ((155879/250000),(431131/500000)), ((396017/500000),1), ((124471/1000000),(506621/1000000)), ((31009/250000),(138121/250000)), ((411093/500000),1)]
def cutGroup8 : List Cut := [⟨23,1,false,(105313/250000)⟩, ⟨23,3,true,(531991/1000000)⟩, ⟨24,8,false,(141931/250000)⟩, ⟨25,5,true,(531991/1000000)⟩, ⟨26,2,true,(530647/1000000)⟩, ⟨27,0,true,(125787/1000000)⟩, ⟨28,1,true,(62127/500000)⟩, ⟨29,11,false,(506621/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((125787/1000000),(461887/1000000)), ((62127/500000),(105313/250000)), ((530647/1000000),(863109/1000000)), ((531991/1000000),(40173/50000)), ((530647/1000000),(863381/1000000)), ((531991/1000000),(874253/1000000)), ((468919/1000000),(863387/1000000)), ((211009/1000000),(573511/1000000)), ((35357/200000),(141931/250000)), ((155879/250000),(431131/500000)), ((31721/40000),1), ((1966/15625),(486609/1000000)), ((62127/500000),(544237/1000000)), ((823661/1000000),1)]
def cutGroup9 : List Cut := [⟨0,10,true,(31721/40000)⟩, ⟨2,12,false,(544237/1000000)⟩, ⟨30,12,true,(62127/500000)⟩, ⟨31,11,true,(1966/15625)⟩, ⟨4,11,false,(486609/1000000)⟩, ⟨32,2,false,(863109/1000000)⟩, ⟨5,3,false,(40173/50000)⟩, ⟨33,13,true,(823661/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((125787/1000000),(461887/1000000)), ((62127/500000),(105313/250000)), ((530647/1000000),(863109/1000000)), ((531991/1000000),(40173/50000)), ((530647/1000000),(863381/1000000)), ((531991/1000000),(13659/15625)), ((94639/200000),(861817/1000000)), ((26743/125000),(573511/1000000)), ((88667/500000),(141931/250000)), ((624991/1000000),(857443/1000000)), ((31721/40000),1), ((1966/15625),(486609/1000000)), ((62127/500000),(544237/1000000)), ((823661/1000000),1)]
def cutGroup10 : List Cut := [⟨34,5,false,(13659/15625)⟩, ⟨35,6,false,(862759/1000000)⟩, ⟨42,6,false,(861817/1000000)⟩, ⟨37,9,false,(857443/1000000)⟩, ⟨11,9,true,(624991/1000000)⟩, ⟨13,7,true,(26743/125000)⟩, ⟨14,8,true,(88667/500000)⟩, ⟨15,6,true,(94639/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((12587/100000),(461887/1000000)), ((62127/500000),(105313/250000)), ((530647/1000000),(862749/1000000)), ((531991/1000000),(40173/50000)), ((530647/1000000),(862749/1000000)), ((531991/1000000),(874069/1000000)), ((94639/200000),(861817/1000000)), ((26743/125000),(71311/125000)), ((88667/500000),(141931/250000)), ((624991/1000000),(857443/1000000)), ((31721/40000),1), ((12587/100000),(486609/1000000)), ((62149/500000),(544237/1000000)), ((823661/1000000),1)]
def cutGroup11 : List Cut := [⟨15,7,false,(71311/125000)⟩, ⟨38,4,false,(863109/1000000)⟩, ⟨39,0,true,(12587/100000)⟩, ⟨40,11,true,(12587/100000)⟩, ⟨17,2,false,(862749/1000000)⟩, ⟨18,4,false,(862749/1000000)⟩, ⟨19,5,false,(874069/1000000)⟩, ⟨20,12,true,(62149/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨21,1,true,(62149/500000)⟩, ⟨41,4,true,(531991/1000000)⟩, ⟨22,0,false,(115357/250000)⟩, ⟨23,1,false,(209833/500000)⟩, ⟨23,3,true,(532459/1000000)⟩, ⟨24,8,false,(560943/1000000)⟩, ⟨25,5,true,(532459/1000000)⟩, ⟨26,2,true,(531991/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact coordinate_bounds p hbox hs hstate46


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-301803059/62500000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-33768183377/200000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1768591011/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-88213645779/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14448055299/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-98239538491/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-23657404103/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-25236292049/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((26976510979/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-41149838769/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((3619/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-433568413/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5952206089/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (688821777593/1000000000000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨389, false, (666396083037/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨358, false, (468009/1000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨349, false, (39778700889/50000000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨125, false, (806951114727/1000000000000)⟩, ⟨248, false, (29668345909/50000000000)⟩, ⟨247, false, (361312527231/500000000000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨19, false, (407197579163/1000000000000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨48, false, (67759/100000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨45, false, (657828311301/1000000000000)⟩, ⟨39, false, (5141611841/6250000000)⟩, ⟨25, false, (156029225631/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨349, true, (282642876919/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (341377807087/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (381979731739/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (15217764627/62500000000)⟩, ⟨37, true, (33768183377/200000000000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨28, true, (399272227/4000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17561431791/100000000000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (688821777593/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((688821777593/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (467541/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((467541/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (467541/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((467541/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (666396083037/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((666396083037/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (33397188357/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((33397188357/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (468009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((468009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (862749/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((862749/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (39778700889/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((39778700889/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (468009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((468009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437851/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437851/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (806951114727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((806951114727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (29668345909/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((29668345909/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (361312527231/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((361312527231/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (658622192913/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((658622192913/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (29665792023/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((29665792023/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87413/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87413/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (407197579163/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((407197579163/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (748199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((748199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87413/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87413/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (645507939051/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((645507939051/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (411795900239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((411795900239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (67759/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((67759/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (748199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((748199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (657828311301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((657828311301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5141611841/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5141611841/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (156029225631/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((156029225631/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (531991/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-531991/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (282642876919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-282642876919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (532459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-532459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (137251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-137251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (341377807087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-341377807087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (532459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-532459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (381979731739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-381979731739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (15217764627/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-15217764627/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (33768183377/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-33768183377/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (531991/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-531991/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (342171688699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-342171688699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (399272227/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-399272227/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17561431791/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17561431791/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (88204099761/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-88204099761/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 62, 42], ⟨39, true, (8871/25000)⟩⟩, ⟨.polynomial 1, [17, 65, 28], ⟨69, false, (68813/100000)⟩⟩, ⟨.polynomial 2, [83, 72, 80, 76, 28], ⟨13, true, (60423/500000)⟩⟩, ⟨.polynomial 3, [60, 53, 59, 54, 18], ⟨146, true, (166921/1000000)⟩⟩, ⟨.polynomial 4, [61, 43, 59, 44, 18], ⟨148, true, (48343/250000)⟩⟩, ⟨.polynomial 5, [73, 43, 72, 44, 29], ⟨589, true, (18689/200000)⟩⟩, ⟨.polynomial 6, [84, 46, 76, 63, 17], ⟨14, true, (216249/1000000)⟩⟩, ⟨.polynomial 7, [0, 42, 77, 44, 9], ⟨17, true, (98511/1000000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (98511/1000000)⟩, ⟨14, true, (216249/1000000)⟩, ⟨589, true, (18689/200000)⟩, ⟨148, true, (48343/250000)⟩, ⟨146, true, (166921/1000000)⟩, ⟨13, true, (60423/500000)⟩, ⟨69, false, (68813/100000)⟩, ⟨39, true, (8871/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 43, 62, 45, 10], ⟨127, true, (173817/1000000)⟩⟩, ⟨.polynomial 9, [60, 44, 55, 46, 11], ⟨137, true, (52933/250000)⟩⟩, ⟨.polynomial 10, [86, 51, 71, 68, 20], ⟨38, true, (21101/200000)⟩⟩, ⟨.polynomial 11, [82, 5, 72, 50, 30], ⟨489, true, (5183/50000)⟩⟩, ⟨.polynomial 12, [76, 42, 73, 44, 30], ⟨689, true, (60471/500000)⟩⟩, ⟨.polynomial 13, [12, 51, 80, 60, 34], ⟨359, true, (16977/125000)⟩⟩, ⟨.polynomial 14, [81, 2, 75, 52, 35], ⟨589, true, (56741/500000)⟩⟩, ⟨.polynomial 15, [77, 2, 76, 43, 13], ⟨789, true, (55069/500000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (55069/500000)⟩, ⟨589, true, (56741/500000)⟩, ⟨359, true, (16977/125000)⟩, ⟨689, true, (60471/500000)⟩, ⟨489, true, (5183/50000)⟩, ⟨38, true, (21101/200000)⟩, ⟨137, true, (52933/250000)⟩, ⟨127, true, (173817/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 96, 80, 73, 82, 72, 28], ⟨16, true, (154831/1000000)⟩⟩, ⟨.polynomial 17, [74, 62, 54, 76, 8, 67, 30], ⟨136, true, (6429/62500)⟩⟩, ⟨.polynomial 18, [58, 60, 53, 65, 55, 4, 22], ⟨457, true, (18801/200000)⟩⟩, ⟨.polynomial 19, [61, 12, 81, 70, 18, 56, 20], ⟨37, true, (21951/100000)⟩⟩, ⟨.polynomial 20, [48, 13, 82, 16, 83, 57, 21], ⟨67, true, (65857/500000)⟩⟩, ⟨.polynomial 21, [54, 72, 63, 61, 7, 58, 22], ⟨357, true, (7537/40000)⟩⟩, ⟨.polynomial 22, [96, 59, 92, 71, 19, 3, 29], ⟨47, true, (160737/1000000)⟩⟩, ⟨.polynomial 23, [103, 58, 80, 92, 101, 4, 46], ⟨257, true, (19959/200000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (19959/200000)⟩, ⟨47, true, (160737/1000000)⟩, ⟨357, true, (7537/40000)⟩, ⟨67, true, (65857/500000)⟩, ⟨37, true, (21951/100000)⟩, ⟨457, true, (18801/200000)⟩, ⟨136, true, (6429/62500)⟩, ⟨16, true, (154831/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 55, 12, 16, 85, 61, 45], ⟨178, true, (12227/100000)⟩⟩, ⟨.polynomial 25, [77, 56, 65, 67, 76, 58, 32], ⟨479, true, (51133/500000)⟩⟩, ⟨.polynomial 26, [106, 13, 82, 87, 103, 14, 36], ⟨46, true, (4363/40000)⟩⟩, ⟨.polynomial 27, [0, 91, 63], ⟨48, true, (11803/40000)⟩⟩, ⟨.polynomial 28, [5, 90, 2], ⟨49, true, (356003/1000000)⟩⟩, ⟨.polynomial 29, [98, 21, 64], ⟨15, true, (284511/1000000)⟩⟩, ⟨.polynomial 30, [13, 94, 62], ⟨18, true, (340831/1000000)⟩⟩, ⟨.polynomial 31, [7, 22, 66], ⟨125, true, (91653/250000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (91653/250000)⟩, ⟨18, true, (340831/1000000)⟩, ⟨15, true, (284511/1000000)⟩, ⟨49, true, (356003/1000000)⟩, ⟨48, true, (11803/40000)⟩, ⟨46, true, (4363/40000)⟩, ⟨479, true, (51133/500000)⟩, ⟨178, true, (12227/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 74, 63], ⟨139, true, (99433/250000)⟩⟩, ⟨.polynomial 33, [14, 70, 68], ⟨145, true, (56001/200000)⟩⟩, ⟨.polynomial 34, [71, 8, 65], ⟨149, true, (144133/500000)⟩⟩, ⟨.polynomial 35, [10, 66, 19], ⟨189, true, (10169/31250)⟩⟩, ⟨.polynomial 36, [6], ⟨13, true, (284511/1000000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (143999/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [63, 80, 100, 18, 27, 54], ⟨78, false, (332283/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [61, 75, 103, 12, 120, 99, 97], ⟨236, true, (1852/15625)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (1852/15625)⟩, ⟨78, false, (332283/500000)⟩, ⟨134, false, (143999/200000)⟩, ⟨13, true, (284511/1000000)⟩, ⟨189, true, (10169/31250)⟩, ⟨149, true, (144133/500000)⟩, ⟨145, true, (56001/200000)⟩, ⟨139, true, (99433/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨236, true, (1852/15625)⟩, ⟨78, false, (332283/500000)⟩, ⟨134, false, (143999/200000)⟩, ⟨13, true, (284511/1000000)⟩, ⟨189, true, (10169/31250)⟩, ⟨149, true, (144133/500000)⟩, ⟨145, true, (56001/200000)⟩, ⟨139, true, (99433/250000)⟩, ⟨125, true, (91653/250000)⟩, ⟨18, true, (340831/1000000)⟩, ⟨15, true, (284511/1000000)⟩, ⟨49, true, (356003/1000000)⟩, ⟨48, true, (11803/40000)⟩, ⟨479, true, (51133/500000)⟩, ⟨257, true, (19959/200000)⟩, ⟨357, true, (7537/40000)⟩, ⟨67, true, (65857/500000)⟩, ⟨136, true, (6429/62500)⟩, ⟨16, true, (154831/1000000)⟩, ⟨589, true, (56741/500000)⟩, ⟨489, true, (5183/50000)⟩, ⟨137, true, (52933/250000)⟩, ⟨127, true, (173817/1000000)⟩, ⟨17, true, (98511/1000000)⟩, ⟨148, true, (48343/250000)⟩, ⟨146, true, (166921/1000000)⟩, ⟨189, false, (688821777593/1000000000000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨389, false, (666396083037/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨358, false, (468009/1000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨349, false, (39778700889/50000000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨248, false, (29668345909/50000000000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨19, false, (407197579163/1000000000000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨48, false, (67759/100000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (15217764627/62500000000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17561431791/100000000000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 22, 23, 25, 28, 30, 31, 32, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 101, 102, 104, 105, 107, 109, 112, 114, 115, 118, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [44, 54, 23, 79, 12, 58, 24], ⟨478, true, (68287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [43, 52, 77, 19, 81, 7, 59], ⟨456, true, (134949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [44, 53, 78, 20, 13, 7, 22], ⟨469, true, (39493/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [45, 54, 79, 21, 44, 29], ⟨169, false, (568197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [46, 55, 80, 22, 78, 8], ⟨689, true, (12671/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [6, 54, 81, 21, 83, 57, 24], ⟨569, true, (7693/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [45, 72, 77, 6, 28, 27, 62], ⟨167, true, (62139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 32, 24, 73, 93, 92, 90], ⟨26, true, (26229/250000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (26229/250000)⟩, ⟨167, true, (62139/500000)⟩, ⟨569, true, (7693/62500)⟩, ⟨689, true, (12671/100000)⟩, ⟨169, false, (568197/1000000)⟩, ⟨469, true, (39493/250000)⟩, ⟨456, true, (134949/1000000)⟩, ⟨478, true, (68287/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [42, 5, 68, 74, 75, 15], ⟨136, true, (1699/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [42, 63, 30, 24, 12, 19], ⟨17, true, (25123/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [43, 64, 31, 25, 42, 41], ⟨378, false, (136719/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [42, 62, 72, 2, 76, 67, 10], ⟨467, true, (12599/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [42, 62, 71, 33, 80, 18, 69], ⟨457, true, (124169/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [2, 62, 74, 75, 16, 3, 22], ⟨16, true, (10791/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [42, 68, 70, 1, 99, 98, 97], ⟨27, true, (15753/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 69, 71, 2, 97, 96, 18], ⟨37, true, (345207/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (345207/1000000)⟩, ⟨27, true, (15753/125000)⟩, ⟨16, true, (10791/62500)⟩, ⟨457, true, (124169/1000000)⟩, ⟨467, true, (12599/100000)⟩, ⟨378, false, (136719/250000)⟩, ⟨17, true, (25123/250000)⟩, ⟨136, true, (1699/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [44, 70, 72, 3, 88, 24], ⟨127, true, (44709/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 71, 73, 4, 52, 19], ⟨347, false, (8229/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 68, 31, 74, 30, 27, 92], ⟨78, true, (192217/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 69, 32, 75, 74, 70, 14], ⟨678, true, (19941/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 68, 70, 13, 26, 18, 77], ⟨457, true, (65237/500000)⟩⟩, ⟨.polynomial 0, [5, 96, 80], ⟨39, true, (531207/1000000)⟩⟩, ⟨.polynomial 38, [101, 12, 76], ⟨15, true, (71623/250000)⟩⟩, ⟨.polynomial 39, [9, 99, 74], ⟨18, true, (5604/15625)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (5604/15625)⟩, ⟨15, true, (71623/250000)⟩, ⟨39, true, (531207/1000000)⟩, ⟨457, true, (65237/500000)⟩, ⟨678, true, (19941/200000)⟩, ⟨78, true, (192217/500000)⟩, ⟨347, false, (8229/15625)⟩, ⟨127, true, (44709/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [24, 95, 90], ⟨234, true, (19033/62500)⟩⟩, ⟨.polynomial 41, [39, 8, 79], ⟨125, true, (371631/1000000)⟩⟩, ⟨.polynomial 42, [92, 88, 14], ⟨347, true, (31199/100000)⟩⟩, ⟨.polynomial 43, [93, 87, 24], ⟨349, true, (85993/250000)⟩⟩, ⟨.polynomial 44, [7, 84, 82], ⟨145, true, (158237/500000)⟩⟩, ⟨.polynomial 45, [96, 91, 95, 50, 11], ⟨136, true, (131413/1000000)⟩⟩, ⟨.polynomial 4, [102, 88, 100, 1, 68], ⟨148, true, (209247/1000000)⟩⟩, ⟨.polynomial 46, [34, 2, 8, 98, 64], ⟨14, true, (281177/1000000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (281177/1000000)⟩, ⟨148, true, (209247/1000000)⟩, ⟨136, true, (131413/1000000)⟩, ⟨145, true, (158237/500000)⟩, ⟨349, true, (85993/250000)⟩, ⟨347, true, (31199/100000)⟩, ⟨125, true, (371631/1000000)⟩, ⟨234, true, (19033/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨14, true, (281177/1000000)⟩, ⟨148, true, (209247/1000000)⟩, ⟨136, true, (131413/1000000)⟩, ⟨145, true, (158237/500000)⟩, ⟨349, true, (85993/250000)⟩, ⟨347, true, (31199/100000)⟩, ⟨125, true, (371631/1000000)⟩, ⟨234, true, (19033/62500)⟩, ⟨18, true, (5604/15625)⟩, ⟨15, true, (71623/250000)⟩, ⟨39, true, (531207/1000000)⟩, ⟨457, true, (65237/500000)⟩, ⟨678, true, (19941/200000)⟩, ⟨78, true, (192217/500000)⟩, ⟨347, false, (8229/15625)⟩, ⟨27, true, (15753/125000)⟩, ⟨378, false, (136719/250000)⟩, ⟨26, true, (26229/250000)⟩, ⟨167, true, (62139/500000)⟩, ⟨569, true, (7693/62500)⟩, ⟨456, true, (134949/1000000)⟩, ⟨134, false, (143999/200000)⟩, ⟨13, true, (284511/1000000)⟩, ⟨149, true, (144133/500000)⟩, ⟨139, true, (99433/250000)⟩, ⟨48, true, (11803/40000)⟩, ⟨589, true, (56741/500000)⟩, ⟨137, true, (52933/250000)⟩, ⟨146, true, (166921/1000000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨389, false, (666396083037/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨248, false, (29668345909/50000000000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨48, false, (67759/100000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (15217764627/62500000000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 24, 25, 26, 30, 34, 35, 37, 39, 44, 51, 53, 57, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [0, 52, 9, 54, 30], ⟨17, true, (28229/250000)⟩⟩, ⟨.polynomial 8, [70, 53, 7, 55, 31], ⟨127, true, (35967/200000)⟩⟩, ⟨.polynomial 11, [27, 28, 73, 58, 44], ⟨489, true, (112143/1000000)⟩⟩, ⟨.polynomial 14, [78, 0, 74, 58, 47], ⟨589, true, (29089/250000)⟩⟩, ⟨.polynomial 47, [53, 14, 77, 28, 12, 62, 35], ⟨16, true, (44923/250000)⟩⟩, ⟨.polynomial 48, [52, 8, 55, 33, 24, 59, 34], ⟨567, true, (120637/1000000)⟩⟩, ⟨.polynomial 22, [84, 60, 15, 11, 28, 17, 40], ⟨47, true, (101987/500000)⟩⟩, ⟨.polynomial 23, [88, 59, 76, 83, 87, 18, 53], ⟨257, true, (13041/125000)⟩⟩]
def state9 : List Endpoint := [⟨257, true, (13041/125000)⟩, ⟨47, true, (101987/500000)⟩, ⟨567, true, (120637/1000000)⟩, ⟨16, true, (44923/250000)⟩, ⟨589, true, (29089/250000)⟩, ⟨489, true, (112143/1000000)⟩, ⟨127, true, (35967/200000)⟩, ⟨17, true, (28229/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [31, 67, 32, 61, 12, 57, 29], ⟨689, true, (66519/500000)⟩⟩, ⟨.polynomial 25, [74, 57, 12, 66, 73, 59, 43], ⟨479, true, (21261/200000)⟩⟩, ⟨.polynomial 26, [91, 1, 78, 81, 27, 7, 46], ⟨46, true, (56969/500000)⟩⟩, ⟨.polynomial 27, [0, 84, 64], ⟨48, true, (149969/500000)⟩⟩, ⟨.polynomial 28, [5, 84, 2], ⟨49, true, (403279/1000000)⟩⟩, ⟨.polynomial 29, [89, 12, 65], ⟨15, true, (74729/250000)⟩⟩, ⟨.polynomial 30, [9, 87, 63], ⟨18, true, (91423/250000)⟩⟩, ⟨.polynomial 31, [7, 13, 67], ⟨125, true, (377163/1000000)⟩⟩]
def state10 : List Endpoint := [⟨125, true, (377163/1000000)⟩, ⟨18, true, (91423/250000)⟩, ⟨15, true, (74729/250000)⟩, ⟨49, true, (403279/1000000)⟩, ⟨48, true, (149969/500000)⟩, ⟨46, true, (56969/500000)⟩, ⟨479, true, (21261/200000)⟩, ⟨689, true, (66519/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [70, 6, 64], ⟨149, true, (58461/200000)⟩⟩, ⟨.polynomial 50, [69, 11, 35], ⟨156, true, (67583/200000)⟩⟩, ⟨.polynomial 51, [0, 48], ⟨146, true, (183477/1000000)⟩⟩, ⟨.polynomial 52, [26], ⟨123, true, (19033/62500)⟩⟩, ⟨.polynomial 36, [6], ⟨13, true, (74729/250000)⟩⟩, ⟨.polynomial 37, [24], ⟨134, false, (341763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 75, 95, 11, 104, 29, 92], ⟨236, true, (7627/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 75, 22, 99, 12, 43, 4], ⟨467, true, (7977/62500)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (7977/62500)⟩, ⟨236, true, (7627/62500)⟩, ⟨134, false, (341763/500000)⟩, ⟨13, true, (74729/250000)⟩, ⟨123, true, (19033/62500)⟩, ⟨146, true, (183477/1000000)⟩, ⟨156, true, (67583/200000)⟩, ⟨149, true, (58461/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 76, 23, 100, 12, 80, 25], ⟨478, true, (69781/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [66, 74, 98, 20, 102, 28, 81], ⟨456, true, (69741/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [67, 75, 99, 21, 13, 9, 23], ⟨469, true, (42681/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 90, 95, 4, 11, 88, 30], ⟨156, true, (44971/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [67, 91, 96, 5, 26, 55, 82], ⟨167, true, (125221/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 82, 95, 97, 44, 22, 42], ⟨67, true, (89371/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 11, 32, 93, 62, 59], ⟨169, false, (11067/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [45, 7, 91, 94, 113, 112, 46], ⟨26, true, (2839/25000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (2839/25000)⟩, ⟨169, false, (11067/20000)⟩, ⟨67, true, (89371/500000)⟩, ⟨167, true, (125221/1000000)⟩, ⟨156, true, (44971/125000)⟩, ⟨469, true, (42681/250000)⟩, ⟨456, true, (69741/500000)⟩, ⟨478, true, (69781/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨26, true, (2839/25000)⟩, ⟨169, false, (11067/20000)⟩, ⟨67, true, (89371/500000)⟩, ⟨167, true, (125221/1000000)⟩, ⟨156, true, (44971/125000)⟩, ⟨469, true, (42681/250000)⟩, ⟨456, true, (69741/500000)⟩, ⟨478, true, (69781/500000)⟩, ⟨236, true, (7627/62500)⟩, ⟨134, false, (341763/500000)⟩, ⟨13, true, (74729/250000)⟩, ⟨123, true, (19033/62500)⟩, ⟨149, true, (58461/200000)⟩, ⟨125, true, (377163/1000000)⟩, ⟨18, true, (91423/250000)⟩, ⟨15, true, (74729/250000)⟩, ⟨48, true, (149969/500000)⟩, ⟨479, true, (21261/200000)⟩, ⟨257, true, (13041/125000)⟩, ⟨589, true, (29089/250000)⟩, ⟨17, true, (28229/250000)⟩, ⟨14, true, (281177/1000000)⟩, ⟨136, true, (131413/1000000)⟩, ⟨145, true, (158237/500000)⟩, ⟨347, true, (31199/100000)⟩, ⟨457, true, (65237/500000)⟩, ⟨678, true, (19941/200000)⟩, ⟨27, true, (15753/125000)⟩, ⟨378, false, (136719/250000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨48, false, (67759/100000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 20, 22, 24, 28, 31, 32, 34, 35, 37, 43, 44, 47, 48, 56, 59, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [34, 49, 58, 22, 24, 53, 7], ⟨467, true, (132651/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [29, 27, 59, 60, 11, 21, 15], ⟨16, true, (189813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 53, 55, 27, 78, 77, 12], ⟨37, true, (353881/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [35, 54, 56, 28, 24, 18], ⟨17, true, (28847/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [36, 55, 57, 29, 71, 17], ⟨127, true, (36187/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [37, 56, 58, 30, 41, 14], ⟨347, false, (100939/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [37, 54, 23, 59, 22, 20, 75], ⟨78, true, (49159/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 54, 55, 10, 30, 13, 61], ⟨457, true, (13837/100000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (13837/100000)⟩, ⟨78, true, (49159/125000)⟩, ⟨347, false, (100939/200000)⟩, ⟨127, true, (36187/200000)⟩, ⟨17, true, (28847/250000)⟩, ⟨37, true, (353881/1000000)⟩, ⟨16, true, (189813/1000000)⟩, ⟨467, true, (132651/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [5, 78, 64], ⟨39, true, (539881/1000000)⟩⟩, ⟨.polynomial 38, [83, 5, 60], ⟨15, true, (75347/250000)⟩⟩, ⟨.polynomial 39, [8, 81, 59], ⟨18, true, (375813/1000000)⟩⟩, ⟨.polynomial 53, [13, 81, 58], ⟨69, true, (182371/500000)⟩⟩, ⟨.polynomial 40, [20, 78, 74], ⟨234, true, (4813/15625)⟩⟩, ⟨.polynomial 41, [31, 8, 64], ⟨125, true, (378263/1000000)⟩⟩, ⟨.polynomial 42, [76, 73, 13], ⟨347, true, (318651/1000000)⟩⟩, ⟨.polynomial 43, [77, 72, 20], ⟨349, true, (89181/250000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (89181/250000)⟩, ⟨347, true, (318651/1000000)⟩, ⟨125, true, (378263/1000000)⟩, ⟨234, true, (4813/15625)⟩, ⟨69, true, (182371/500000)⟩, ⟨18, true, (375813/1000000)⟩, ⟨15, true, (75347/250000)⟩, ⟨39, true, (539881/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [8, 69, 67], ⟨145, true, (32437/100000)⟩⟩, ⟨.polynomial 54, [4, 46, 28, 1, 26], ⟨239, true, (42271/125000)⟩⟩, ⟨.polynomial 45, [81, 77, 80, 48, 12], ⟨136, true, (137131/1000000)⟩⟩, ⟨.polynomial 4, [86, 74, 84, 2, 57], ⟨148, true, (13287/62500)⟩⟩, ⟨.polynomial 55, [95, 3, 10, 84, 55], ⟨45, true, (6199/25000)⟩⟩, ⟨.polynomial 46, [31, 4, 11, 84, 56], ⟨14, true, (29839/100000)⟩⟩, ⟨.polynomial 7, [0, 73, 12, 75, 54], ⟨17, true, (119303/1000000)⟩⟩, ⟨.polynomial 8, [90, 74, 9, 76, 55], ⟨127, true, (90577/500000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (90577/500000)⟩, ⟨17, true, (119303/1000000)⟩, ⟨14, true, (29839/100000)⟩, ⟨45, true, (6199/25000)⟩, ⟨148, true, (13287/62500)⟩, ⟨136, true, (137131/1000000)⟩, ⟨239, true, (42271/125000)⟩, ⟨145, true, (32437/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [40, 43, 93, 79, 66], ⟨489, true, (711/6250)⟩⟩, ⟨.polynomial 14, [98, 0, 94, 79, 69], ⟨589, true, (116903/1000000)⟩⟩, ⟨.polynomial 22, [101, 79, 16, 11, 36, 18, 61], ⟨47, true, (108301/500000)⟩⟩, ⟨.polynomial 56, [12, 77, 83, 10, 11, 78, 62], ⟨479, true, (107767/1000000)⟩⟩, ⟨.polynomial 23, [106, 79, 95, 102, 105, 20, 74], ⟨257, true, (10531/100000)⟩⟩, ⟨.polynomial 49, [41, 87, 58, 81, 13, 78, 38], ⟨689, true, (142421/1000000)⟩⟩, ⟨.polynomial 26, [108, 0, 96, 99, 30, 5, 67], ⟨46, true, (23429/200000)⟩⟩, ⟨.polynomial 27, [0, 102, 83], ⟨48, true, (60629/200000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (60629/200000)⟩, ⟨46, true, (23429/200000)⟩, ⟨689, true, (142421/1000000)⟩, ⟨257, true, (10531/100000)⟩, ⟨479, true, (107767/1000000)⟩, ⟨47, true, (108301/500000)⟩, ⟨589, true, (116903/1000000)⟩, ⟨489, true, (711/6250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨48, true, (60629/200000)⟩, ⟨46, true, (23429/200000)⟩, ⟨689, true, (142421/1000000)⟩, ⟨257, true, (10531/100000)⟩, ⟨479, true, (107767/1000000)⟩, ⟨47, true, (108301/500000)⟩, ⟨589, true, (116903/1000000)⟩, ⟨489, true, (711/6250)⟩, ⟨127, true, (90577/500000)⟩, ⟨17, true, (119303/1000000)⟩, ⟨14, true, (29839/100000)⟩, ⟨45, true, (6199/25000)⟩, ⟨148, true, (13287/62500)⟩, ⟨136, true, (137131/1000000)⟩, ⟨239, true, (42271/125000)⟩, ⟨145, true, (32437/100000)⟩, ⟨347, true, (318651/1000000)⟩, ⟨234, true, (4813/15625)⟩, ⟨69, true, (182371/500000)⟩, ⟨18, true, (375813/1000000)⟩, ⟨39, true, (539881/1000000)⟩, ⟨457, true, (13837/100000)⟩, ⟨78, true, (49159/125000)⟩, ⟨347, false, (100939/200000)⟩, ⟨16, true, (189813/1000000)⟩, ⟨467, true, (132651/1000000)⟩, ⟨67, true, (89371/500000)⟩, ⟨156, true, (44971/125000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨48, false, (67759/100000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 30, 31, 34, 36, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [5, 70, 4], ⟨49, true, (417369/1000000)⟩⟩, ⟨.polynomial 29, [75, 10, 52], ⟨15, true, (305303/1000000)⟩⟩, ⟨.polynomial 57, [73, 42, 4], ⟨69, false, (638709/1000000)⟩⟩, ⟨.polynomial 31, [6, 11, 54], ⟨125, true, (47433/125000)⟩⟩, ⟨.polynomial 34, [57, 8, 52], ⟨149, true, (293767/1000000)⟩⟩, ⟨.polynomial 51, [32, 37], ⟨146, true, (195343/1000000)⟩⟩, ⟨.polynomial 52, [23], ⟨123, true, (4813/15625)⟩⟩, ⟨.polynomial 36, [5], ⟨13, true, (305303/1000000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (305303/1000000)⟩, ⟨123, true, (4813/15625)⟩, ⟨146, true, (195343/1000000)⟩, ⟨149, true, (293767/1000000)⟩, ⟨125, true, (47433/125000)⟩, ⟨69, false, (638709/1000000)⟩, ⟨15, true, (305303/1000000)⟩, ⟨49, true, (417369/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [23], ⟨134, false, (67563/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [54, 61, 80, 10, 88, 26, 77], ⟨236, true, (122513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 61, 19, 84, 10, 65, 22], ⟨478, true, (70253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [52, 60, 82, 35, 22, 26, 66], ⟨456, true, (7051/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [53, 61, 83, 36, 11, 7, 19], ⟨469, true, (10867/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [10, 60, 83, 39, 82, 15], ⟨789, true, (30447/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [54, 0, 84, 36, 54], ⟨78, false, (329671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 77, 81, 5, 11, 75, 30], ⟨156, true, (365549/1000000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (365549/1000000)⟩, ⟨78, false, (329671/500000)⟩, ⟨789, true, (30447/250000)⟩, ⟨469, true, (10867/62500)⟩, ⟨456, true, (7051/50000)⟩, ⟨478, true, (70253/500000)⟩, ⟨236, true, (122513/1000000)⟩, ⟨134, false, (67563/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [55, 78, 82, 6, 24, 46, 69], ⟨167, true, (31357/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 11, 30, 79, 50, 48], ⟨169, false, (549871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [41, 43, 77, 80, 97, 96, 46], ⟨26, true, (57227/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [42, 44, 78, 81, 11, 29, 28], ⟨16, true, (20119/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [54, 69, 78, 33, 36, 73, 9], ⟨467, true, (134171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [53, 72, 74, 42, 31, 19], ⟨17, true, (60041/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [54, 73, 75, 43, 89, 18], ⟨127, true, (181393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 74, 76, 44, 59, 14], ⟨347, false, (24997/50000)⟩⟩]
def state19 : List Endpoint := [⟨347, false, (24997/50000)⟩, ⟨127, true, (181393/1000000)⟩, ⟨17, true, (60041/500000)⟩, ⟨467, true, (134171/1000000)⟩, ⟨16, true, (20119/100000)⟩, ⟨26, true, (57227/500000)⟩, ⟨169, false, (549871/1000000)⟩, ⟨167, true, (31357/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 72, 28, 77, 100, 16, 44], ⟨37, true, (359297/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [56, 73, 29, 78, 26, 5, 43], ⟨67, true, (185767/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 74, 30, 79, 26, 45, 95], ⟨78, true, (9941/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [58, 75, 31, 80, 44, 20, 41], ⟨237, true, (157013/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 76, 32, 81, 80, 77, 30], ⟨678, true, (10283/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 76, 77, 12, 44, 17, 83], ⟨457, true, (140253/1000000)⟩⟩, ⟨.polynomial 0, [5, 100, 86], ⟨39, true, (545297/1000000)⟩⟩, ⟨.polynomial 38, [105, 9, 82], ⟨15, true, (153041/500000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (153041/500000)⟩, ⟨39, true, (545297/1000000)⟩, ⟨457, true, (140253/1000000)⟩, ⟨678, true, (10283/100000)⟩, ⟨237, true, (157013/500000)⟩, ⟨78, true, (9941/25000)⟩, ⟨67, true, (185767/1000000)⟩, ⟨37, true, (359297/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨15, true, (153041/500000)⟩, ⟨39, true, (545297/1000000)⟩, ⟨457, true, (140253/1000000)⟩, ⟨678, true, (10283/100000)⟩, ⟨237, true, (157013/500000)⟩, ⟨78, true, (9941/25000)⟩, ⟨67, true, (185767/1000000)⟩, ⟨347, false, (24997/50000)⟩, ⟨127, true, (181393/1000000)⟩, ⟨467, true, (134171/1000000)⟩, ⟨16, true, (20119/100000)⟩, ⟨26, true, (57227/500000)⟩, ⟨156, true, (365549/1000000)⟩, ⟨78, false, (329671/500000)⟩, ⟨469, true, (10867/62500)⟩, ⟨236, true, (122513/1000000)⟩, ⟨134, false, (67563/100000)⟩, ⟨13, true, (305303/1000000)⟩, ⟨123, true, (4813/15625)⟩, ⟨149, true, (293767/1000000)⟩, ⟨48, true, (60629/200000)⟩, ⟨257, true, (10531/100000)⟩, ⟨589, true, (116903/1000000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 16, 17, 19, 22, 23, 24, 25, 27, 32, 35, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [10, 65, 43], ⟨18, true, (38719/100000)⟩⟩, ⟨.polynomial 53, [7, 65, 42], ⟨69, true, (371767/1000000)⟩⟩, ⟨.polynomial 40, [17, 62, 58], ⟨234, true, (308513/1000000)⟩⟩, ⟨.polynomial 41, [24, 11, 48], ⟨125, true, (379703/1000000)⟩⟩, ⟨.polynomial 42, [60, 57, 13], ⟨347, true, (320171/1000000)⟩⟩, ⟨.polynomial 43, [61, 56, 19], ⟨349, true, (5623/15625)⟩⟩, ⟨.polynomial 44, [8, 53, 51], ⟨145, true, (326253/1000000)⟩⟩, ⟨.polynomial 54, [4, 31, 25, 1, 23], ⟨239, true, (43211/125000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (43211/125000)⟩, ⟨145, true, (326253/1000000)⟩, ⟨349, true, (5623/15625)⟩, ⟨347, true, (320171/1000000)⟩, ⟨125, true, (379703/1000000)⟩, ⟨234, true, (308513/1000000)⟩, ⟨69, true, (371767/1000000)⟩, ⟨18, true, (38719/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [65, 61, 64, 33, 15], ⟨136, true, (34609/250000)⟩⟩, ⟨.polynomial 4, [70, 58, 68, 2, 42], ⟨148, true, (213389/1000000)⟩⟩, ⟨.polynomial 55, [79, 3, 10, 68, 40], ⟨45, true, (62467/250000)⟩⟩, ⟨.polynomial 46, [28, 4, 11, 68, 41], ⟨14, true, (60871/200000)⟩⟩, ⟨.polynomial 7, [0, 57, 12, 59, 39], ⟨17, true, (121423/1000000)⟩⟩, ⟨.polynomial 8, [74, 58, 9, 60, 40], ⟨127, true, (567/3125)⟩⟩, ⟨.polynomial 11, [34, 36, 77, 63, 51], ⟨489, true, (114377/1000000)⟩⟩, ⟨.polynomial 14, [82, 0, 78, 63, 54], ⟨589, true, (14639/125000)⟩⟩]
def state22 : List Endpoint := [⟨589, true, (14639/125000)⟩, ⟨489, true, (114377/1000000)⟩, ⟨127, true, (567/3125)⟩, ⟨17, true, (121423/1000000)⟩, ⟨14, true, (60871/200000)⟩, ⟨45, true, (62467/250000)⟩, ⟨148, true, (213389/1000000)⟩, ⟨136, true, (34609/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [85, 63, 16, 11, 33, 18, 46], ⟨47, true, (110283/500000)⟩⟩, ⟨.polynomial 56, [12, 61, 67, 10, 11, 62, 47], ⟨479, true, (108473/1000000)⟩⟩, ⟨.polynomial 23, [90, 63, 79, 86, 89, 20, 58], ⟨257, true, (13193/125000)⟩⟩, ⟨.polynomial 49, [38, 71, 43, 65, 13, 62, 35], ⟨689, true, (1809/12500)⟩⟩, ⟨.polynomial 26, [92, 0, 80, 83, 31, 5, 52], ⟨46, true, (23561/200000)⟩⟩, ⟨.polynomial 27, [0, 86, 67], ⟨48, true, (60761/200000)⟩⟩, ⟨.polynomial 28, [5, 86, 4], ⟨49, true, (422039/1000000)⟩⟩, ⟨.polynomial 29, [91, 10, 68], ⟨15, true, (307423/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (307423/1000000)⟩, ⟨49, true, (422039/1000000)⟩, ⟨48, true, (60761/200000)⟩, ⟨46, true, (23561/200000)⟩, ⟨689, true, (1809/12500)⟩, ⟨257, true, (13193/125000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨47, true, (110283/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [89, 59, 4], ⟨69, false, (63641/100000)⟩⟩, ⟨.polynomial 31, [6, 11, 70], ⟨125, true, (23749/62500)⟩⟩, ⟨.polynomial 34, [73, 8, 68], ⟨149, true, (294473/1000000)⟩⟩, ⟨.polynomial 51, [39, 54], ⟨146, true, (99241/500000)⟩⟩, ⟨.polynomial 52, [25], ⟨123, true, (308513/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨13, true, (307423/1000000)⟩⟩, ⟨.polynomial 37, [23], ⟨134, false, (673747/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 76, 18, 99, 9, 80, 21], ⟨478, true, (28143/200000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (28143/200000)⟩, ⟨134, false, (673747/1000000)⟩, ⟨13, true, (307423/1000000)⟩, ⟨123, true, (308513/1000000)⟩, ⟨146, true, (99241/500000)⟩, ⟨149, true, (294473/1000000)⟩, ⟨125, true, (23749/62500)⟩, ⟨69, false, (63641/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 75, 97, 42, 21, 25, 81], ⟨456, true, (141491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [69, 76, 98, 43, 10, 6, 18], ⟨469, true, (43751/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [9, 75, 98, 40, 97, 14], ⟨789, true, (30641/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [48, 38, 100, 41, 108, 39, 97], ⟨236, true, (4967/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [71, 1, 100, 41, 71], ⟨78, false, (329283/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [71, 93, 97, 1, 11, 91, 30], ⟨156, true, (366923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [72, 94, 98, 2, 24, 63, 85], ⟨167, true, (125473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 11, 30, 95, 67, 65], ⟨169, false, (68631/125000)⟩⟩]
def state25 : List Endpoint := [⟨169, false, (68631/125000)⟩, ⟨167, true, (125473/1000000)⟩, ⟨156, true, (366923/1000000)⟩, ⟨78, false, (329283/500000)⟩, ⟨236, true, (4967/40000)⟩, ⟨789, true, (30641/250000)⟩, ⟨469, true, (43751/250000)⟩, ⟨456, true, (141491/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [47, 49, 93, 96, 113, 112, 63], ⟨26, true, (57329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [48, 50, 94, 97, 11, 29, 28], ⟨16, true, (20537/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [71, 85, 94, 33, 37, 89, 10], ⟨467, true, (134519/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [70, 88, 90, 45, 31, 19], ⟨17, true, (12169/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [71, 89, 91, 46, 105, 18], ⟨127, true, (22687/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [72, 90, 92, 47, 76, 14], ⟨347, false, (249403/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [72, 88, 28, 93, 116, 16, 47], ⟨37, true, (361651/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [73, 89, 29, 94, 26, 5, 45], ⟨67, true, (188637/1000000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (188637/1000000)⟩, ⟨37, true, (361651/1000000)⟩, ⟨347, false, (249403/500000)⟩, ⟨127, true, (22687/125000)⟩, ⟨17, true, (12169/100000)⟩, ⟨467, true, (134519/1000000)⟩, ⟨16, true, (20537/100000)⟩, ⟨26, true, (57329/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (188637/1000000)⟩, ⟨37, true, (361651/1000000)⟩, ⟨347, false, (249403/500000)⟩, ⟨127, true, (22687/125000)⟩, ⟨17, true, (12169/100000)⟩, ⟨467, true, (134519/1000000)⟩, ⟨16, true, (20537/100000)⟩, ⟨26, true, (57329/500000)⟩, ⟨169, false, (68631/125000)⟩, ⟨167, true, (125473/1000000)⟩, ⟨156, true, (366923/1000000)⟩, ⟨78, false, (329283/500000)⟩, ⟨236, true, (4967/40000)⟩, ⟨469, true, (43751/250000)⟩, ⟨456, true, (141491/1000000)⟩, ⟨134, false, (673747/1000000)⟩, ⟨13, true, (307423/1000000)⟩, ⟨123, true, (308513/1000000)⟩, ⟨149, true, (294473/1000000)⟩, ⟨48, true, (60761/200000)⟩, ⟨689, true, (1809/12500)⟩, ⟨257, true, (13193/125000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨589, true, (14639/125000)⟩, ⟨239, true, (43211/125000)⟩, ⟨145, true, (326253/1000000)⟩, ⟨234, true, (308513/1000000)⟩, ⟨18, true, (38719/100000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨34, true, (342171688699/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 28, 29, 30, 32, 40, 41, 45, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [31, 47, 22, 52, 19, 27, 68], ⟨78, true, (80153/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [32, 48, 23, 53, 27, 18, 25], ⟨237, true, (315907/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [33, 49, 24, 54, 53, 50, 22], ⟨678, true, (103287/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 49, 50, 12, 28, 17, 56], ⟨457, true, (70361/500000)⟩⟩, ⟨.polynomial 0, [5, 73, 59], ⟨39, true, (547651/1000000)⟩⟩, ⟨.polynomial 38, [78, 9, 55], ⟨15, true, (30769/100000)⟩⟩, ⟨.polynomial 39, [12, 76, 54], ⟨18, true, (39137/100000)⟩⟩, ⟨.polynomial 53, [7, 76, 53], ⟨69, true, (374637/1000000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (374637/1000000)⟩, ⟨18, true, (39137/100000)⟩, ⟨15, true, (30769/100000)⟩, ⟨39, true, (547651/1000000)⟩, ⟨457, true, (70361/500000)⟩, ⟨678, true, (103287/1000000)⟩, ⟨237, true, (315907/1000000)⟩, ⟨78, true, (80153/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [20, 73, 69], ⟨234, true, (12407/40000)⟩⟩, ⟨.polynomial 41, [30, 12, 59], ⟨125, true, (9501/25000)⟩⟩, ⟨.polynomial 42, [71, 68, 15], ⟨347, true, (320519/1000000)⟩⟩, ⟨.polynomial 43, [72, 67, 24], ⟨349, true, (90251/250000)⟩⟩, ⟨.polynomial 44, [8, 64, 62], ⟨145, true, (163361/500000)⟩⟩, ⟨.polynomial 58, [88, 71, 14, 74, 15], ⟨36, true, (16403/125000)⟩⟩, ⟨.polynomial 54, [5, 43, 31, 2, 29], ⟨239, true, (348411/1000000)⟩⟩, ⟨.polynomial 45, [77, 73, 76, 45, 17], ⟨136, true, (111/800)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (111/800)⟩, ⟨239, true, (348411/1000000)⟩, ⟨36, true, (16403/125000)⟩, ⟨145, true, (163361/500000)⟩, ⟨349, true, (90251/250000)⟩, ⟨347, true, (320519/1000000)⟩, ⟨125, true, (9501/25000)⟩, ⟨234, true, (12407/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 4, [82, 70, 80, 3, 54], ⟨148, true, (53397/250000)⟩⟩, ⟨.polynomial 55, [91, 4, 11, 80, 52], ⟨45, true, (250413/1000000)⟩⟩, ⟨.polynomial 46, [34, 5, 12, 80, 53], ⟨14, true, (76579/250000)⟩⟩, ⟨.polynomial 7, [0, 69, 13, 71, 51], ⟨17, true, (122133/1000000)⟩⟩, ⟨.polynomial 8, [86, 70, 10, 72, 52], ⟨127, true, (181507/1000000)⟩⟩, ⟨.polynomial 11, [40, 44, 89, 75, 63], ⟨489, true, (57269/500000)⟩⟩, ⟨.polynomial 14, [94, 0, 90, 75, 66], ⟨589, true, (117167/1000000)⟩⟩, ⟨.polynomial 22, [97, 75, 17, 12, 39, 19, 58], ⟨47, true, (110899/500000)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (110899/500000)⟩, ⟨589, true, (117167/1000000)⟩, ⟨489, true, (57269/500000)⟩, ⟨127, true, (181507/1000000)⟩, ⟨17, true, (122133/1000000)⟩, ⟨14, true, (76579/250000)⟩, ⟨45, true, (250413/1000000)⟩, ⟨148, true, (53397/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [13, 73, 79, 11, 12, 74, 59], ⟨479, true, (108683/1000000)⟩⟩, ⟨.polynomial 23, [102, 75, 91, 98, 101, 21, 70], ⟨257, true, (52801/500000)⟩⟩, ⟨.polynomial 49, [44, 83, 55, 77, 14, 74, 41], ⟨689, true, (72689/500000)⟩⟩, ⟨.polynomial 26, [104, 0, 92, 95, 34, 5, 64], ⟨46, true, (23597/200000)⟩⟩, ⟨.polynomial 59, [14, 0, 89], ⟨34, true, (342209/1000000)⟩⟩, ⟨.polynomial 27, [1, 99, 80], ⟨48, true, (60797/200000)⟩⟩, ⟨.polynomial 28, [6, 99, 5], ⟨49, true, (423481/1000000)⟩⟩, ⟨.polynomial 29, [104, 11, 81], ⟨15, true, (308133/1000000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (308133/1000000)⟩, ⟨49, true, (423481/1000000)⟩, ⟨48, true, (60797/200000)⟩, ⟨34, true, (342209/1000000)⟩, ⟨46, true, (23597/200000)⟩, ⟨689, true, (72689/500000)⟩, ⟨257, true, (52801/500000)⟩, ⟨479, true, (108683/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [102, 72, 5], ⟨69, false, (79469/125000)⟩⟩, ⟨.polynomial 31, [7, 12, 83], ⟨125, true, (380109/1000000)⟩⟩, ⟨.polynomial 34, [86, 9, 81], ⟨149, true, (294683/1000000)⟩⟩, ⟨.polynomial 51, [45, 67], ⟨146, true, (49807/250000)⟩⟩, ⟨.polynomial 52, [27], ⟨123, true, (12407/40000)⟩⟩, ⟨.polynomial 36, [5], ⟨13, true, (308133/1000000)⟩⟩, ⟨.polynomial 37, [25], ⟨134, false, (336639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [82, 89, 19, 112, 9, 93, 22], ⟨478, true, (14077/100000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (14077/100000)⟩, ⟨134, false, (336639/500000)⟩, ⟨13, true, (308133/1000000)⟩, ⟨123, true, (12407/40000)⟩, ⟨146, true, (49807/250000)⟩, ⟨149, true, (294683/1000000)⟩, ⟨125, true, (380109/1000000)⟩, ⟨69, false, (79469/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [81, 88, 110, 46, 22, 27, 94], ⟨456, true, (141617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [82, 89, 111, 47, 10, 6, 19], ⟨469, true, (17533/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [9, 88, 111, 42, 110, 15], ⟨789, true, (122787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [54, 40, 113, 43, 121, 41, 110], ⟨236, true, (62239/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [84, 1, 113, 43, 84], ⟨78, false, (658343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [84, 106, 110, 1, 11, 104, 32], ⟨156, true, (73453/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [85, 107, 111, 2, 25, 76, 98], ⟨167, true, (125483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 11, 31, 108, 80, 78], ⟨169, false, (274423/500000)⟩⟩]
def state32 : List Endpoint := [⟨169, false, (274423/500000)⟩, ⟨167, true, (125483/1000000)⟩, ⟨156, true, (73453/200000)⟩, ⟨78, false, (658343/1000000)⟩, ⟨236, true, (62239/500000)⟩, ⟨789, true, (122787/1000000)⟩, ⟨469, true, (17533/100000)⟩, ⟨456, true, (141617/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨169, false, (274423/500000)⟩, ⟨167, true, (125483/1000000)⟩, ⟨156, true, (73453/200000)⟩, ⟨78, false, (658343/1000000)⟩, ⟨236, true, (62239/500000)⟩, ⟨469, true, (17533/100000)⟩, ⟨456, true, (141617/1000000)⟩, ⟨478, true, (14077/100000)⟩, ⟨134, false, (336639/500000)⟩, ⟨13, true, (308133/1000000)⟩, ⟨123, true, (12407/40000)⟩, ⟨149, true, (294683/1000000)⟩, ⟨125, true, (380109/1000000)⟩, ⟨15, true, (308133/1000000)⟩, ⟨48, true, (60797/200000)⟩, ⟨34, true, (342209/1000000)⟩, ⟨46, true, (23597/200000)⟩, ⟨689, true, (72689/500000)⟩, ⟨257, true, (52801/500000)⟩, ⟨479, true, (108683/1000000)⟩, ⟨589, true, (117167/1000000)⟩, ⟨17, true, (122133/1000000)⟩, ⟨14, true, (76579/250000)⟩, ⟨136, true, (111/800)⟩, ⟨239, true, (348411/1000000)⟩, ⟨145, true, (163361/500000)⟩, ⟨347, true, (320519/1000000)⟩, ⟨234, true, (12407/40000)⟩, ⟨69, true, (374637/1000000)⟩, ⟨18, true, (39137/100000)⟩, ⟨39, true, (547651/1000000)⟩, ⟨457, true, (70361/500000)⟩, ⟨37, true, (361651/1000000)⟩, ⟨347, false, (249403/500000)⟩, ⟨467, true, (134519/1000000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 28, 29, 32, 33, 35, 37, 39, 40, 41, 43, 44, 49, 50, 53, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [33, 34, 65, 68, 84, 83, 35], ⟨26, true, (28677/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [34, 35, 66, 69, 16, 33], ⟨36, true, (131231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [35, 36, 67, 70, 11, 24, 23], ⟨16, true, (206633/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [44, 58, 67, 26, 29, 62, 10], ⟨467, true, (134601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [43, 61, 63, 35, 26, 17], ⟨17, true, (122221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [44, 62, 64, 36, 78, 17], ⟨127, true, (181521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 63, 65, 37, 49, 14], ⟨347, false, (124631/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 61, 26, 66, 22, 16, 37], ⟨37, true, (181277/500000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (181277/500000)⟩, ⟨347, false, (124631/250000)⟩, ⟨127, true, (181521/1000000)⟩, ⟨17, true, (122221/1000000)⟩, ⟨467, true, (134601/1000000)⟩, ⟨16, true, (206633/1000000)⟩, ⟨36, true, (131231/1000000)⟩, ⟨26, true, (28677/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 62, 27, 67, 24, 5, 36], ⟨67, true, (189643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [47, 63, 28, 68, 23, 38, 84], ⟨78, true, (401877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 64, 29, 69, 37, 20, 34], ⟨237, true, (15889/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 65, 30, 70, 69, 66, 28], ⟨678, true, (51709/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 65, 66, 13, 37, 18, 72], ⟨457, true, (140841/1000000)⟩⟩, ⟨.polynomial 60, [11, 29, 81], ⟨34, true, (42777/125000)⟩⟩, ⟨.polynomial 0, [6, 90, 76], ⟨39, true, (274277/500000)⟩⟩, ⟨.polynomial 38, [95, 10, 72], ⟨15, true, (308221/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (308221/1000000)⟩, ⟨39, true, (274277/500000)⟩, ⟨34, true, (42777/125000)⟩, ⟨457, true, (140841/1000000)⟩, ⟨678, true, (51709/500000)⟩, ⟨237, true, (15889/50000)⟩, ⟨78, true, (401877/1000000)⟩, ⟨67, true, (189643/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 39, [13, 93, 71], ⟨18, true, (392633/1000000)⟩⟩, ⟨.polynomial 53, [8, 93, 70], ⟨69, true, (375643/1000000)⟩⟩, ⟨.polynomial 40, [22, 90, 86], ⟨234, true, (155239/500000)⟩⟩, ⟨.polynomial 41, [37, 13, 76], ⟨125, true, (380123/1000000)⟩⟩, ⟨.polynomial 42, [88, 85, 16], ⟨347, true, (320601/1000000)⟩⟩, ⟨.polynomial 43, [89, 84, 26], ⟨349, true, (36133/100000)⟩⟩, ⟨.polynomial 44, [9, 81, 79], ⟨145, true, (326841/1000000)⟩⟩, ⟨.polynomial 58, [9, 88, 15, 91, 16], ⟨36, true, (5259/40000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (5259/40000)⟩, ⟨145, true, (326841/1000000)⟩, ⟨349, true, (36133/100000)⟩, ⟨347, true, (320601/1000000)⟩, ⟨125, true, (380123/1000000)⟩, ⟨234, true, (155239/500000)⟩, ⟨69, true, (375643/1000000)⟩, ⟨18, true, (392633/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [5, 60, 34, 2, 32], ⟨239, true, (174937/500000)⟩⟩, ⟨.polynomial 45, [94, 90, 93, 62, 18], ⟨136, true, (138829/1000000)⟩⟩, ⟨.polynomial 4, [99, 87, 97, 3, 71], ⟨148, true, (106819/500000)⟩⟩, ⟨.polynomial 55, [108, 4, 11, 97, 69], ⟨45, true, (250571/1000000)⟩⟩, ⟨.polynomial 46, [37, 5, 12, 97, 70], ⟨14, true, (61391/200000)⟩⟩, ⟨.polynomial 7, [0, 86, 13, 88, 68], ⟨17, true, (61183/500000)⟩⟩, ⟨.polynomial 8, [103, 87, 10, 89, 69], ⟨127, true, (45381/250000)⟩⟩, ⟨.polynomial 11, [45, 51, 106, 92, 80], ⟨489, true, (114581/1000000)⟩⟩]
def state36 : List Endpoint := [⟨489, true, (114581/1000000)⟩, ⟨127, true, (45381/250000)⟩, ⟨17, true, (61183/500000)⟩, ⟨14, true, (61391/200000)⟩, ⟨45, true, (250571/1000000)⟩, ⟨148, true, (106819/500000)⟩, ⟨136, true, (138829/1000000)⟩, ⟨239, true, (174937/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨489, true, (114581/1000000)⟩, ⟨127, true, (45381/250000)⟩, ⟨17, true, (61183/500000)⟩, ⟨14, true, (61391/200000)⟩, ⟨45, true, (250571/1000000)⟩, ⟨148, true, (106819/500000)⟩, ⟨136, true, (138829/1000000)⟩, ⟨239, true, (174937/500000)⟩, ⟨36, true, (5259/40000)⟩, ⟨145, true, (326841/1000000)⟩, ⟨349, true, (36133/100000)⟩, ⟨347, true, (320601/1000000)⟩, ⟨234, true, (155239/500000)⟩, ⟨69, true, (375643/1000000)⟩, ⟨18, true, (392633/1000000)⟩, ⟨15, true, (308221/1000000)⟩, ⟨39, true, (274277/500000)⟩, ⟨457, true, (140841/1000000)⟩, ⟨678, true, (51709/500000)⟩, ⟨237, true, (15889/50000)⟩, ⟨78, true, (401877/1000000)⟩, ⟨67, true, (189643/1000000)⟩, ⟨37, true, (181277/500000)⟩, ⟨347, false, (124631/250000)⟩, ⟨467, true, (134601/1000000)⟩, ⟨16, true, (206633/1000000)⟩, ⟨26, true, (28677/250000)⟩, ⟨156, true, (73453/200000)⟩, ⟨78, false, (658343/1000000)⟩, ⟨134, false, (336639/500000)⟩, ⟨13, true, (308133/1000000)⟩, ⟨149, true, (294683/1000000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 31, 34, 35, 40, 41, 43, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [76, 0, 72, 57, 48], ⟨589, true, (117181/1000000)⟩⟩, ⟨.polynomial 22, [79, 57, 16, 12, 31, 18, 40], ⟨47, true, (222183/1000000)⟩⟩, ⟨.polynomial 56, [13, 55, 61, 11, 12, 56, 41], ⟨479, true, (5437/50000)⟩⟩, ⟨.polynomial 23, [83, 57, 73, 80, 82, 20, 52], ⟨257, true, (105617/1000000)⟩⟩, ⟨.polynomial 49, [35, 65, 37, 59, 14, 56, 33], ⟨689, true, (145553/1000000)⟩⟩, ⟨.polynomial 26, [85, 0, 74, 77, 31, 5, 46], ⟨46, true, (118033/1000000)⟩⟩, ⟨.polynomial 59, [14, 0, 71], ⟨34, true, (85627/250000)⟩⟩, ⟨.polynomial 27, [1, 81, 62], ⟨48, true, (304033/1000000)⟩⟩]
def state37 : List Endpoint := [⟨48, true, (304033/1000000)⟩, ⟨34, true, (85627/250000)⟩, ⟨46, true, (118033/1000000)⟩, ⟨689, true, (145553/1000000)⟩, ⟨257, true, (105617/1000000)⟩, ⟨479, true, (5437/50000)⟩, ⟨47, true, (222183/1000000)⟩, ⟨589, true, (117181/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [6, 81, 5], ⟨49, true, (423923/1000000)⟩⟩, ⟨.polynomial 29, [86, 11, 63], ⟨15, true, (154183/500000)⟩⟩, ⟨.polynomial 57, [84, 54, 5], ⟨69, false, (635577/1000000)⟩⟩, ⟨.polynomial 31, [7, 12, 65], ⟨125, true, (380141/1000000)⟩⟩, ⟨.polynomial 34, [68, 9, 63], ⟨149, true, (14737/50000)⟩⟩, ⟨.polynomial 51, [40, 49], ⟨146, true, (99707/500000)⟩⟩, ⟨.polynomial 52, [26], ⟨123, true, (155239/500000)⟩⟩, ⟨.polynomial 36, [5], ⟨13, true, (154183/500000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (154183/500000)⟩, ⟨123, true, (155239/500000)⟩, ⟨146, true, (99707/500000)⟩, ⟨149, true, (14737/50000)⟩, ⟨125, true, (380141/1000000)⟩, ⟨69, false, (635577/1000000)⟩, ⟨15, true, (154183/500000)⟩, ⟨49, true, (423923/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [25], ⟨134, false, (673159/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [64, 71, 19, 94, 9, 75, 22], ⟨478, true, (8799/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [63, 70, 92, 43, 22, 27, 76], ⟨456, true, (141651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [64, 71, 93, 44, 10, 6, 19], ⟨469, true, (7017/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [9, 70, 93, 41, 92, 15], ⟨789, true, (61423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [49, 39, 95, 42, 102, 40, 92], ⟨236, true, (124753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [66, 1, 95, 42, 66], ⟨78, false, (164571/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 88, 92, 1, 11, 86, 32], ⟨156, true, (45919/125000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (45919/125000)⟩, ⟨78, false, (164571/250000)⟩, ⟨236, true, (124753/1000000)⟩, ⟨789, true, (61423/500000)⟩, ⟨469, true, (7017/40000)⟩, ⟨456, true, (141651/1000000)⟩, ⟨478, true, (8799/62500)⟩, ⟨134, false, (673159/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [67, 89, 93, 2, 25, 58, 80], ⟨167, true, (62743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 11, 31, 90, 62, 60], ⟨169, false, (109759/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [49, 50, 88, 91, 107, 106, 58], ⟨26, true, (717/6250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [50, 51, 89, 92, 20, 49], ⟨36, true, (131529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [51, 52, 90, 93, 12, 31, 30], ⟨16, true, (207021/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [67, 81, 90, 35, 40, 85, 11], ⟨467, true, (134621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [66, 84, 86, 47, 33, 20], ⟨17, true, (24479/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [67, 85, 87, 48, 101, 19], ⟨127, true, (22691/125000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (22691/125000)⟩, ⟨17, true, (24479/200000)⟩, ⟨467, true, (134621/1000000)⟩, ⟨16, true, (207021/1000000)⟩, ⟨36, true, (131529/1000000)⟩, ⟨26, true, (717/6250)⟩, ⟨169, false, (109759/200000)⟩, ⟨167, true, (62743/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, true, (22691/125000)⟩, ⟨17, true, (24479/200000)⟩, ⟨467, true, (134621/1000000)⟩, ⟨16, true, (207021/1000000)⟩, ⟨36, true, (131529/1000000)⟩, ⟨26, true, (717/6250)⟩, ⟨169, false, (109759/200000)⟩, ⟨167, true, (62743/500000)⟩, ⟨156, true, (45919/125000)⟩, ⟨78, false, (164571/250000)⟩, ⟨236, true, (124753/1000000)⟩, ⟨469, true, (7017/40000)⟩, ⟨456, true, (141651/1000000)⟩, ⟨134, false, (673159/1000000)⟩, ⟨13, true, (154183/500000)⟩, ⟨123, true, (155239/500000)⟩, ⟨149, true, (14737/50000)⟩, ⟨48, true, (304033/1000000)⟩, ⟨34, true, (85627/250000)⟩, ⟨46, true, (118033/1000000)⟩, ⟨689, true, (145553/1000000)⟩, ⟨479, true, (5437/50000)⟩, ⟨589, true, (117181/1000000)⟩, ⟨239, true, (174937/500000)⟩, ⟨145, true, (326841/1000000)⟩, ⟨234, true, (155239/500000)⟩, ⟨69, true, (375643/1000000)⟩, ⟨18, true, (392633/1000000)⟩, ⟨39, true, (274277/500000)⟩, ⟨457, true, (140841/1000000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 24, 25, 26, 27, 29, 31, 39, 41, 44, 45, 46, 48, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 52, 54, 29, 38, 13], ⟨347, false, (124613/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [34, 50, 22, 55, 19, 15, 29], ⟨37, true, (362933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 51, 23, 56, 21, 5, 28], ⟨67, true, (189971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [36, 52, 24, 57, 20, 30, 73], ⟨78, true, (12569/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [37, 53, 25, 58, 29, 19, 27], ⟨237, true, (159157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 54, 26, 59, 58, 55, 25], ⟨678, true, (103453/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 54, 55, 13, 30, 18, 61], ⟨457, true, (140871/1000000)⟩⟩, ⟨.polynomial 60, [11, 26, 70], ⟨34, true, (171281/500000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (171281/500000)⟩, ⟨457, true, (140871/1000000)⟩, ⟨678, true, (103453/1000000)⟩, ⟨237, true, (159157/500000)⟩, ⟨78, true, (12569/31250)⟩, ⟨67, true, (189971/1000000)⟩, ⟨37, true, (362933/1000000)⟩, ⟨347, false, (124613/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 0, [6, 79, 65], ⟨39, true, (548933/1000000)⟩⟩, ⟨.polynomial 38, [84, 10, 61], ⟨15, true, (61679/200000)⟩⟩, ⟨.polynomial 53, [7, 81, 58], ⟨69, true, (375971/1000000)⟩⟩, ⟨.polynomial 40, [21, 78, 74], ⟨234, true, (310753/1000000)⟩⟩, ⟨.polynomial 42, [75, 72, 14], ⟨347, true, (320621/1000000)⟩⟩, ⟨.polynomial 43, [76, 71, 24], ⟨349, true, (14457/40000)⟩⟩, ⟨.polynomial 44, [7, 68, 66], ⟨145, true, (326871/1000000)⟩⟩, ⟨.polynomial 58, [7, 75, 13, 78, 14], ⟨36, true, (131629/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (131629/1000000)⟩, ⟨145, true, (326871/1000000)⟩, ⟨349, true, (14457/40000)⟩, ⟨347, true, (320621/1000000)⟩, ⟨234, true, (310753/1000000)⟩, ⟨69, true, (375971/1000000)⟩, ⟨15, true, (61679/200000)⟩, ⟨39, true, (548933/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [4, 47, 31, 2, 29], ⟨239, true, (10947/31250)⟩⟩, ⟨.polynomial 45, [81, 77, 80, 49, 16], ⟨136, true, (138849/1000000)⟩⟩, ⟨.polynomial 4, [86, 74, 84, 3, 58], ⟨148, true, (213651/1000000)⟩⟩, ⟨.polynomial 55, [95, 4, 9, 84, 56], ⟨45, true, (250617/1000000)⟩⟩, ⟨.polynomial 46, [34, 5, 10, 84, 57], ⟨14, true, (307161/1000000)⟩⟩, ⟨.polynomial 7, [0, 73, 11, 75, 55], ⟨17, true, (61221/500000)⟩⟩, ⟨.polynomial 11, [39, 44, 92, 78, 66], ⟨489, true, (3581/31250)⟩⟩, ⟨.polynomial 14, [97, 0, 93, 78, 69], ⟨589, true, (23437/200000)⟩⟩]
def state43 : List Endpoint := [⟨589, true, (23437/200000)⟩, ⟨489, true, (3581/31250)⟩, ⟨17, true, (61221/500000)⟩, ⟨14, true, (307161/1000000)⟩, ⟨45, true, (250617/1000000)⟩, ⟨148, true, (213651/1000000)⟩, ⟨136, true, (138849/1000000)⟩, ⟨239, true, (10947/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 22, [100, 78, 14, 11, 38, 17, 61], ⟨47, true, (6947/31250)⟩⟩, ⟨.polynomial 56, [12, 76, 82, 10, 11, 77, 62], ⟨479, true, (27189/250000)⟩⟩, ⟨.polynomial 23, [104, 78, 94, 101, 103, 19, 73], ⟨257, true, (105621/1000000)⟩⟩, ⟨.polynomial 49, [43, 86, 58, 80, 13, 77, 40], ⟨689, true, (91/625)⟩⟩, ⟨.polynomial 26, [106, 0, 95, 98, 33, 5, 67], ⟨46, true, (23609/200000)⟩⟩, ⟨.polynomial 59, [13, 0, 92], ⟨34, true, (171337/500000)⟩⟩, ⟨.polynomial 27, [1, 102, 83], ⟨48, true, (60809/200000)⟩⟩, ⟨.polynomial 28, [6, 102, 5], ⟨49, true, (21203/50000)⟩⟩]
def state44 : List Endpoint := [⟨49, true, (21203/50000)⟩, ⟨48, true, (60809/200000)⟩, ⟨34, true, (171337/500000)⟩, ⟨46, true, (23609/200000)⟩, ⟨689, true, (91/625)⟩, ⟨257, true, (105621/1000000)⟩, ⟨479, true, (27189/250000)⟩, ⟨47, true, (6947/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [107, 10, 84], ⟨15, true, (154221/500000)⟩⟩, ⟨.polynomial 57, [105, 75, 5], ⟨69, false, (63553/100000)⟩⟩, ⟨.polynomial 31, [7, 34, 86], ⟨125, true, (380149/1000000)⟩⟩, ⟨.polynomial 34, [89, 9, 84], ⟨149, true, (73689/250000)⟩⟩, ⟨.polynomial 51, [44, 70], ⟨146, true, (199461/1000000)⟩⟩, ⟨.polynomial 52, [25], ⟨123, true, (310753/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨13, true, (154221/500000)⟩⟩, ⟨.polynomial 37, [24], ⟨134, false, (673129/1000000)⟩⟩]
def state45 : List Endpoint := [⟨134, false, (673129/1000000)⟩, ⟨13, true, (154221/500000)⟩, ⟨123, true, (310753/1000000)⟩, ⟨146, true, (199461/1000000)⟩, ⟨149, true, (73689/250000)⟩, ⟨125, true, (380149/1000000)⟩, ⟨69, false, (63553/100000)⟩, ⟨15, true, (154221/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨134, false, (673129/1000000)⟩, ⟨13, true, (154221/500000)⟩, ⟨123, true, (310753/1000000)⟩, ⟨146, true, (199461/1000000)⟩, ⟨149, true, (73689/250000)⟩, ⟨125, true, (380149/1000000)⟩, ⟨69, false, (63553/100000)⟩, ⟨15, true, (154221/500000)⟩, ⟨49, true, (21203/50000)⟩, ⟨48, true, (60809/200000)⟩, ⟨34, true, (171337/500000)⟩, ⟨46, true, (23609/200000)⟩, ⟨689, true, (91/625)⟩, ⟨479, true, (27189/250000)⟩, ⟨589, true, (23437/200000)⟩, ⟨489, true, (3581/31250)⟩, ⟨17, true, (61221/500000)⟩, ⟨14, true, (307161/1000000)⟩, ⟨45, true, (250617/1000000)⟩, ⟨148, true, (213651/1000000)⟩, ⟨136, true, (138849/1000000)⟩, ⟨239, true, (10947/31250)⟩, ⟨145, true, (326871/1000000)⟩, ⟨347, true, (320621/1000000)⟩, ⟨234, true, (310753/1000000)⟩, ⟨69, true, (375971/1000000)⟩, ⟨39, true, (548933/1000000)⟩, ⟨457, true, (140871/1000000)⟩, ⟨678, true, (103453/1000000)⟩, ⟨237, true, (159157/500000)⟩, ⟨78, true, (12569/31250)⟩, ⟨67, true, (189971/1000000)⟩, ⟨37, true, (362933/1000000)⟩, ⟨347, false, (124613/250000)⟩, ⟨127, true, (22691/125000)⟩, ⟨467, true, (134621/1000000)⟩, ⟨16, true, (207021/1000000)⟩, ⟨78, false, (164571/250000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨89, false, (87413/100000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 60, 16, 83, 9, 64, 19], ⟨478, true, (35197/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [52, 59, 81, 37, 19, 23, 65], ⟨456, true, (141661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [53, 60, 82, 38, 10, 6, 17], ⟨469, true, (43863/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [9, 59, 82, 34, 81, 15], ⟨789, true, (61431/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [41, 32, 84, 35, 91, 33, 81], ⟨236, true, (124831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [55, 1, 84, 35, 55], ⟨78, false, (164567/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [55, 77, 81, 1, 11, 75, 28], ⟨156, true, (367373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [56, 78, 82, 2, 41, 47, 69], ⟨167, true, (125487/1000000)⟩⟩]
def state46 : List Endpoint := [⟨167, true, (125487/1000000)⟩, ⟨156, true, (367373/1000000)⟩, ⟨78, false, (164567/250000)⟩, ⟨236, true, (124831/1000000)⟩, ⟨789, true, (61431/500000)⟩, ⟨469, true, (43863/250000)⟩, ⟨456, true, (141661/1000000)⟩, ⟨478, true, (35197/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 11, 28, 79, 51, 49], ⟨169, false, (274391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [42, 44, 77, 80, 96, 95, 47], ⟨26, true, (114723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [43, 45, 78, 81, 20, 42], ⟨36, true, (2633/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 46, 79, 82, 12, 28, 27], ⟨16, true, (10357/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [56, 70, 79, 32, 35, 74, 11], ⟨467, true, (67313/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [55, 73, 75, 40, 30, 20], ⟨17, true, (122451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [56, 74, 76, 41, 90, 19], ⟨127, true, (181529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [57, 75, 77, 42, 61, 15], ⟨347, false, (249217/500000)⟩⟩]
def state47 : List Endpoint := [⟨347, false, (249217/500000)⟩, ⟨127, true, (181529/1000000)⟩, ⟨17, true, (122451/1000000)⟩, ⟨467, true, (67313/500000)⟩, ⟨16, true, (10357/50000)⟩, ⟨36, true, (2633/20000)⟩, ⟨26, true, (114723/1000000)⟩, ⟨169, false, (274391/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 73, 29, 78, 26, 17, 42], ⟨37, true, (363087/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [58, 74, 30, 79, 28, 5, 42], ⟨67, true, (95037/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [59, 75, 31, 80, 42, 20, 39], ⟨237, true, (15931/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [60, 76, 32, 81, 80, 77, 31], ⟨678, true, (51731/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 76, 77, 12, 42, 18, 83], ⟨457, true, (140879/1000000)⟩⟩, ⟨.polynomial 60, [10, 32, 92], ⟨34, true, (68539/200000)⟩⟩, ⟨.polynomial 0, [5, 101, 87], ⟨39, true, (549087/1000000)⟩⟩, ⟨.polynomial 38, [106, 9, 83], ⟨15, true, (308451/1000000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (308451/1000000)⟩, ⟨39, true, (549087/1000000)⟩, ⟨34, true, (68539/200000)⟩, ⟨457, true, (140879/1000000)⟩, ⟨678, true, (51731/500000)⟩, ⟨237, true, (15931/50000)⟩, ⟨67, true, (95037/500000)⟩, ⟨37, true, (363087/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨15, true, (308451/1000000)⟩, ⟨39, true, (549087/1000000)⟩, ⟨34, true, (68539/200000)⟩, ⟨457, true, (140879/1000000)⟩, ⟨678, true, (51731/500000)⟩, ⟨237, true, (15931/50000)⟩, ⟨67, true, (95037/500000)⟩, ⟨37, true, (363087/1000000)⟩, ⟨347, false, (249217/500000)⟩, ⟨127, true, (181529/1000000)⟩, ⟨467, true, (67313/500000)⟩, ⟨16, true, (10357/50000)⟩, ⟨26, true, (114723/1000000)⟩, ⟨167, true, (125487/1000000)⟩, ⟨156, true, (367373/1000000)⟩, ⟨78, false, (164567/250000)⟩, ⟨469, true, (43863/250000)⟩, ⟨134, false, (673129/1000000)⟩, ⟨13, true, (154221/500000)⟩, ⟨149, true, (73689/250000)⟩, ⟨48, true, (60809/200000)⟩, ⟨589, true, (23437/200000)⟩, ⟨27, true, (15753/125000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨245, false, (658622192913/1000000000000)⟩, ⟨234, false, (29665792023/50000000000)⟩, ⟨18, false, (748199/1000000)⟩, ⟨58, false, (87413/100000)⟩, ⟨15, false, (645507939051/1000000000000)⟩, ⟨49, false, (411795900239/500000000000)⟩, ⟨14, false, (748199/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (531991/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨345, true, (137251/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532459/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531991/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 24, 25, 28, 33, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [54, 51, 10], ⟨347, true, (160313/500000)⟩⟩, ⟨.polynomial 43, [55, 50, 17], ⟨349, true, (90363/250000)⟩⟩, ⟨.polynomial 44, [5, 47, 45], ⟨145, true, (326879/1000000)⟩⟩, ⟨.polynomial 58, [5, 54, 10, 57, 11], ⟨36, true, (131687/1000000)⟩⟩, ⟨.polynomial 45, [59, 55, 58, 28, 12], ⟨136, true, (69427/500000)⟩⟩, ⟨.polynomial 4, [64, 52, 62, 2, 37], ⟨148, true, (42731/200000)⟩⟩, ⟨.polynomial 55, [73, 3, 6, 62, 35], ⟨45, true, (250631/1000000)⟩⟩, ⟨.polynomial 46, [25, 4, 7, 62, 36], ⟨14, true, (76807/250000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (76807/250000)⟩, ⟨45, true, (250631/1000000)⟩, ⟨148, true, (42731/200000)⟩, ⟨136, true, (69427/500000)⟩, ⟨36, true, (131687/1000000)⟩, ⟨145, true, (326879/1000000)⟩, ⟨349, true, (90363/250000)⟩, ⟨347, true, (160313/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 7, [0, 51, 8, 53, 34], ⟨17, true, (61233/500000)⟩⟩, ⟨.polynomial 11, [29, 30, 70, 56, 44], ⟨489, true, (22919/200000)⟩⟩, ⟨.polynomial 14, [75, 0, 71, 56, 47], ⟨589, true, (58593/500000)⟩⟩, ⟨.polynomial 22, [78, 56, 11, 10, 29, 14, 40], ⟨47, true, (111171/500000)⟩⟩, ⟨.polynomial 56, [11, 54, 60, 9, 10, 55, 41], ⟨479, true, (2719/25000)⟩⟩, ⟨.polynomial 23, [82, 56, 72, 79, 81, 16, 51], ⟨257, true, (52811/500000)⟩⟩, ⟨.polynomial 49, [33, 64, 37, 58, 12, 55, 31], ⟨689, true, (145613/1000000)⟩⟩, ⟨.polynomial 26, [84, 0, 73, 76, 27, 5, 46], ⟨46, true, (118049/1000000)⟩⟩]
def state50 : List Endpoint := [⟨46, true, (118049/1000000)⟩, ⟨689, true, (145613/1000000)⟩, ⟨257, true, (52811/500000)⟩, ⟨479, true, (2719/25000)⟩, ⟨47, true, (111171/500000)⟩, ⟨589, true, (58593/500000)⟩, ⟨489, true, (22919/200000)⟩, ⟨17, true, (61233/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [12, 0, 70], ⟨34, true, (21421/62500)⟩⟩, ⟨.polynomial 27, [1, 80, 61], ⟨48, true, (304049/1000000)⟩⟩, ⟨.polynomial 28, [6, 80, 5], ⟨49, true, (212051/500000)⟩⟩, ⟨.polynomial 29, [85, 10, 62], ⟨15, true, (154233/500000)⟩⟩, ⟨.polynomial 31, [6, 29, 63], ⟨125, true, (380151/1000000)⟩⟩, ⟨.polynomial 34, [66, 8, 61], ⟨149, true, (7369/25000)⟩⟩, ⟨.polynomial 51, [36, 48], ⟨146, true, (12467/62500)⟩⟩, ⟨.polynomial 36, [3], ⟨13, true, (154233/500000)⟩⟩]
def state51 : List Endpoint := [⟨13, true, (154233/500000)⟩, ⟨146, true, (12467/62500)⟩, ⟨149, true, (7369/25000)⟩, ⟨125, true, (380151/1000000)⟩, ⟨15, true, (154233/500000)⟩, ⟨49, true, (212051/500000)⟩, ⟨48, true, (304049/1000000)⟩, ⟨34, true, (21421/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 37, [21], ⟨134, false, (673121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 68, 16, 91, 7, 72, 19], ⟨478, true, (140789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [60, 67, 89, 37, 19, 23, 73], ⟨456, true, (4427/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [61, 68, 90, 38, 8, 5, 17], ⟨469, true, (8773/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [43, 32, 91, 34, 98, 33, 88], ⟨236, true, (999/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [62, 83, 87, 0, 8, 81, 26], ⟨156, true, (367379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 7, 25, 84, 57, 55], ⟨169, false, (548779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [39, 41, 82, 85, 101, 100, 53], ⟨26, true, (28681/250000)⟩⟩]
def state52 : List Endpoint := [⟨26, true, (28681/250000)⟩, ⟨169, false, (548779/1000000)⟩, ⟨156, true, (367379/1000000)⟩, ⟨236, true, (999/8000)⟩, ⟨469, true, (8773/50000)⟩, ⟨456, true, (4427/31250)⟩, ⟨478, true, (140789/1000000)⟩, ⟨134, false, (673121/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨26, true, (28681/250000)⟩, ⟨169, false, (548779/1000000)⟩, ⟨156, true, (367379/1000000)⟩, ⟨469, true, (8773/50000)⟩, ⟨456, true, (4427/31250)⟩, ⟨478, true, (140789/1000000)⟩, ⟨134, false, (673121/1000000)⟩, ⟨13, true, (154233/500000)⟩, ⟨149, true, (7369/25000)⟩, ⟨15, true, (154233/500000)⟩, ⟨48, true, (304049/1000000)⟩, ⟨34, true, (21421/62500)⟩, ⟨46, true, (118049/1000000)⟩, ⟨479, true, (2719/25000)⟩, ⟨589, true, (58593/500000)⟩, ⟨14, true, (76807/250000)⟩, ⟨136, true, (69427/500000)⟩, ⟨145, true, (326879/1000000)⟩, ⟨347, true, (160313/500000)⟩, ⟨39, true, (549087/1000000)⟩, ⟨457, true, (140879/1000000)⟩, ⟨37, true, (363087/1000000)⟩, ⟨347, false, (249217/500000)⟩, ⟨467, true, (67313/500000)⟩, ⟨167, true, (125487/1000000)⟩, ⟨139, true, (99433/250000)⟩, ⟨137, true, (52933/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (33397188357/50000000000)⟩, ⟨135, false, (862749/1000000)⟩, ⟨345, false, (468009/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨58, false, (87413/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (532459/1000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 19, 21, 24, 27, 29, 31, 33, 35, 39, 40, 42, 45, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [22, 23, 47, 49, 11, 21], ⟨36, true, (26339/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [31, 38, 47, 17, 19, 42, 6], ⟨467, true, (134627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [30, 41, 43, 22, 17, 11], ⟨17, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 42, 44, 23, 35, 9], ⟨347, false, (49843/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [31, 40, 17, 45, 15, 11, 23], ⟨37, true, (72629/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 40, 41, 29, 22, 9, 47], ⟨457, true, (140881/1000000)⟩⟩, ⟨.polynomial 60, [5, 18, 55], ⟨34, true, (42843/125000)⟩⟩, ⟨.polynomial 0, [2, 62, 51], ⟨39, true, (109829/200000)⟩⟩]
def state53 : List Endpoint := [⟨39, true, (109829/200000)⟩, ⟨34, true, (42843/125000)⟩, ⟨457, true, (140881/1000000)⟩, ⟨37, true, (72629/200000)⟩, ⟨347, false, (49843/100000)⟩, ⟨17, true, (122469/1000000)⟩, ⟨467, true, (134627/1000000)⟩, ⟨36, true, (26339/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [67, 5, 47], ⟨15, true, (308469/1000000)⟩⟩, ⟨.polynomial 42, [58, 56, 7], ⟨347, true, (320627/1000000)⟩⟩, ⟨.polynomial 43, [59, 55, 13], ⟨349, true, (18073/50000)⟩⟩, ⟨.polynomial 44, [5, 52, 50], ⟨145, true, (326881/1000000)⟩⟩, ⟨.polynomial 58, [5, 59, 7, 61, 8], ⟨36, true, (32927/250000)⟩⟩, ⟨.polynomial 45, [63, 60, 62, 39, 9], ⟨136, true, (27771/200000)⟩⟩, ⟨.polynomial 46, [21, 2, 5, 64, 45], ⟨14, true, (307249/1000000)⟩⟩, ⟨.polynomial 7, [0, 54, 6, 56, 43], ⟨17, true, (61237/500000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (61237/500000)⟩, ⟨14, true, (307249/1000000)⟩, ⟨136, true, (27771/200000)⟩, ⟨36, true, (32927/250000)⟩, ⟨145, true, (326881/1000000)⟩, ⟨349, true, (18073/50000)⟩, ⟨347, true, (320627/1000000)⟩, ⟨15, true, (308469/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨17, true, (61237/500000)⟩, ⟨136, true, (27771/200000)⟩, ⟨36, true, (32927/250000)⟩, ⟨145, true, (326881/1000000)⟩, ⟨349, true, (18073/50000)⟩, ⟨347, true, (320627/1000000)⟩, ⟨39, true, (109829/200000)⟩, ⟨26, true, (28681/250000)⟩, ⟨156, true, (367379/1000000)⟩, ⟨456, true, (4427/31250)⟩, ⟨134, false, (673121/1000000)⟩, ⟨149, true, (7369/25000)⟩, ⟨48, true, (304049/1000000)⟩, ⟨589, true, (58593/500000)⟩, ⟨167, true, (125487/1000000)⟩, ⟨139, true, (99433/250000)⟩, ⟨149, false, (467541/1000000)⟩, ⟨145, false, (467541/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (862749/1000000)⟩, ⟨289, false, (437851/500000)⟩, ⟨58, false, (87413/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (88204099761/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 2, 3, 4, 5, 6, 8, 16, 18, 20, 22, 24, 26, 30, 40, 41, 43, 44, 45, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 11, [12, 13, 38, 30, 21], ⟨489, true, (28649/250000)⟩⟩, ⟨.polynomial 56, [6, 26, 32, 4, 5, 27, 20], ⟨479, true, (108761/1000000)⟩⟩, ⟨.polynomial 49, [13, 34, 17, 29, 6, 26, 12], ⟨689, true, (9101/62500)⟩⟩, ⟨.polynomial 26, [48, 0, 39, 41, 10, 2, 23], ⟨46, true, (2361/20000)⟩⟩, ⟨.polynomial 59, [6, 0, 38], ⟨34, true, (171379/500000)⟩⟩, ⟨.polynomial 27, [1, 45, 32], ⟨48, true, (6081/20000)⟩⟩, ⟨.polynomial 29, [49, 6, 32], ⟨15, true, (154237/500000)⟩⟩, ⟨.polynomial 34, [35, 5, 30], ⟨149, true, (294761/1000000)⟩⟩]
def state55 : List Endpoint := [⟨149, true, (294761/1000000)⟩, ⟨15, true, (154237/500000)⟩, ⟨48, true, (6081/20000)⟩, ⟨34, true, (171379/500000)⟩, ⟨46, true, (2361/20000)⟩, ⟨689, true, (9101/62500)⟩, ⟨479, true, (108761/1000000)⟩, ⟨489, true, (28649/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [16, 25], ⟨146, true, (49869/250000)⟩⟩, ⟨.polynomial 36, [2], ⟨13, true, (154237/500000)⟩⟩, ⟨.polynomial 37, [13], ⟨134, false, (673119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [0, 2, 12, 45, 29, 27], ⟨169, false, (274389/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [28, 35, 10, 40, 7, 2, 18], ⟨37, true, (181583/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [1, 35, 36, 27, 16, 22, 42], ⟨457, true, (70441/500000)⟩⟩, ⟨.polynomial 0, [1, 53, 45], ⟨39, true, (274583/500000)⟩⟩, ⟨.polynomial 44, [1, 43, 41], ⟨145, true, (163441/500000)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (163441/500000)⟩, ⟨39, true, (274583/500000)⟩, ⟨457, true, (70441/500000)⟩, ⟨37, true, (181583/500000)⟩, ⟨169, false, (274389/500000)⟩, ⟨134, false, (673119/1000000)⟩, ⟨13, true, (154237/500000)⟩, ⟨146, true, (49869/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨145, true, (163441/500000)⟩, ⟨39, true, (274583/500000)⟩, ⟨149, true, (294761/1000000)⟩, ⟨48, true, (6081/20000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 8, 10, 41, 42, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 37, [0], ⟨134, false, (336559/500000)⟩⟩]
def state57 : List Endpoint := [⟨134, false, (336559/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-274583/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((336559/500000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-294761/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor30 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-6081/20000),[])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (274583/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((274583/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (336559/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((336559/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (294761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((294761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (6081/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((6081/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((126557/1000000),(459123/1000000)), ((3891/31250),(203573/500000)), ((550467/1000000),(85927/100000)), ((1333/2500),(393697/500000)), ((8331/15625),(85927/100000)), ((1333/2500),(218357/250000)), ((60843/125000),(418881/500000)), ((219557/1000000),(107051/200000)), ((88849/500000),(274673/500000)), ((78273/125000),(13221/15625)), ((794543/1000000),1), ((126557/1000000),(469101/1000000)), ((3891/31250),(134983/250000)), ((165589/200000),1)]

def box0 : Box := [((125939/1000000),(115357/250000)), ((124309/1000000),(209833/500000)), ((137469/250000),(862749/1000000)), ((532459/1000000),(40173/50000)), ((531991/1000000),(862749/1000000)), ((532459/1000000),(874069/1000000)), ((94639/200000),(861817/1000000)), ((26743/125000),(71311/125000)), ((88667/500000),(560943/1000000)), ((624991/1000000),(857443/1000000)), ((793951/1000000),1), ((125941/1000000),(96971/200000)), ((124309/1000000),(10871/20000)), ((823661/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125939/1000000)⟩, ⟨1,1,true,(124309/1000000)⟩, ⟨2,2,true,(137469/250000)⟩, ⟨3,10,true,(793951/1000000)⟩, ⟨4,12,false,(10871/20000)⟩, ⟨5,12,true,(124309/1000000)⟩, ⟨6,11,true,(125941/1000000)⟩, ⟨7,11,false,(96971/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125939/1000000),(115357/250000)), ((124309/1000000),(209833/500000)), ((137469/250000),(172547/200000)), ((532459/1000000),(788261/1000000)), ((531991/1000000),(862749/1000000)), ((532459/1000000),(874059/1000000)), ((94639/200000),(53593/62500)), ((26743/125000),(71311/125000)), ((88667/500000),(560943/1000000)), ((625459/1000000),(85063/100000)), ((793951/1000000),1), ((125941/1000000),(96971/200000)), ((124309/1000000),(10871/20000)), ((41361/50000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(172547/200000)⟩, ⟨9,3,false,(788261/1000000)⟩, ⟨10,13,true,(41361/50000)⟩, ⟨11,5,false,(874059/1000000)⟩, ⟨12,6,false,(171917/200000)⟩, ⟨13,6,false,(53593/62500)⟩, ⟨14,9,false,(85063/100000)⟩, ⟨15,9,true,(625459/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125939/1000000),(115357/250000)), ((124309/1000000),(209833/500000)), ((137469/250000),(171917/200000)), ((532459/1000000),(788261/1000000)), ((531991/1000000),(171917/200000)), ((532459/1000000),(873517/1000000)), ((482501/1000000),(53593/62500)), ((54057/250000),(34611/62500)), ((177441/1000000),(560943/1000000)), ((625459/1000000),(85063/100000)), ((793951/1000000),1), ((125941/1000000),(96971/200000)), ((124309/1000000),(10871/20000)), ((41361/50000),1)]
def cutGroup2 : List Cut := [⟨16,7,true,(54057/250000)⟩, ⟨17,8,true,(177441/1000000)⟩, ⟨18,6,true,(482501/1000000)⟩, ⟨18,7,false,(34611/62500)⟩, ⟨19,4,false,(172547/200000)⟩, ⟨20,2,false,(171917/200000)⟩, ⟨21,4,false,(171917/200000)⟩, ⟨22,5,false,(873517/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125939/1000000),(459351/1000000)), ((124401/1000000),(203979/500000)), ((137469/250000),(171917/200000)), ((133247/250000),(788261/1000000)), ((532459/1000000),(171917/200000)), ((133247/250000),(873517/1000000)), ((482501/1000000),(53593/62500)), ((54057/250000),(34611/62500)), ((177441/1000000),(550111/1000000)), ((625459/1000000),(85063/100000)), ((793951/1000000),1), ((125941/1000000),(96971/200000)), ((124401/1000000),(10871/20000)), ((41361/50000),1)]
def cutGroup3 : List Cut := [⟨23,12,true,(124401/1000000)⟩, ⟨24,1,true,(124401/1000000)⟩, ⟨25,4,true,(532459/1000000)⟩, ⟨26,0,false,(459351/1000000)⟩, ⟨27,1,false,(203979/500000)⟩, ⟨27,3,true,(133247/250000)⟩, ⟨28,8,false,(550111/1000000)⟩, ⟨29,5,true,(133247/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63249/500000),(459351/1000000)), ((62247/500000),(203979/500000)), ((549979/1000000),(171917/200000)), ((133247/250000),(788261/1000000)), ((532459/1000000),(171917/200000)), ((133247/250000),(873517/1000000)), ((482501/1000000),(53593/62500)), ((54057/250000),(34611/62500)), ((177441/1000000),(550111/1000000)), ((625459/1000000),(85063/100000)), ((198539/250000),1), ((63257/500000),(484211/1000000)), ((62247/500000),(270091/500000)), ((41361/50000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(63249/500000)⟩, ⟨1,1,true,(62247/500000)⟩, ⟨2,2,true,(549979/1000000)⟩, ⟨30,11,false,(484211/1000000)⟩, ⟨3,10,true,(198539/250000)⟩, ⟨4,12,false,(270091/500000)⟩, ⟨5,12,true,(62247/500000)⟩, ⟨6,11,true,(63257/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63249/500000),(459351/1000000)), ((62247/500000),(203979/500000)), ((549979/1000000),(859463/1000000)), ((133247/250000),(39389/50000)), ((532459/1000000),(171917/200000)), ((133247/250000),(436743/500000)), ((482501/1000000),(168613/200000)), ((54057/250000),(34611/62500)), ((177441/1000000),(550111/1000000)), ((156497/250000),(42313/50000)), ((198539/250000),1), ((63257/500000),(469589/1000000)), ((62247/500000),(270091/500000)), ((827749/1000000),1)]
def cutGroup5 : List Cut := [⟨7,11,false,(469589/1000000)⟩, ⟨8,2,false,(859463/1000000)⟩, ⟨9,3,false,(39389/50000)⟩, ⟨10,13,true,(827749/1000000)⟩, ⟨11,5,false,(436743/500000)⟩, ⟨13,6,false,(168613/200000)⟩, ⟨14,9,false,(42313/50000)⟩, ⟨15,9,true,(156497/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25307/200000),(459351/1000000)), ((62247/500000),(203979/500000)), ((549979/1000000),(859357/1000000)), ((133247/250000),(39389/50000)), ((532459/1000000),(859463/1000000)), ((133247/250000),(436743/500000)), ((15203/31250),(168613/200000)), ((43901/200000),(270173/500000)), ((22207/125000),(550111/1000000)), ((156497/250000),(42313/50000)), ((198539/250000),1), ((25307/200000),(469589/1000000)), ((62247/500000),(270091/500000)), ((827749/1000000),1)]
def cutGroup6 : List Cut := [⟨16,7,true,(43901/200000)⟩, ⟨17,8,true,(22207/125000)⟩, ⟨18,6,true,(15203/31250)⟩, ⟨18,7,false,(270173/500000)⟩, ⟨19,4,false,(859463/1000000)⟩, ⟨31,0,true,(25307/200000)⟩, ⟨32,11,true,(25307/200000)⟩, ⟨20,2,false,(859357/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25307/200000),(22959/50000)), ((3891/31250),(203727/500000)), ((549979/1000000),(859357/1000000)), ((8331/15625),(39389/50000)), ((133247/250000),(859357/1000000)), ((133247/250000),(436723/500000)), ((15203/31250),(168613/200000)), ((43901/200000),(270173/500000)), ((22207/125000),(550111/1000000)), ((156497/250000),(42313/50000)), ((198539/250000),1), ((25307/200000),(469589/1000000)), ((3891/31250),(270091/500000)), ((827749/1000000),1)]
def cutGroup7 : List Cut := [⟨21,4,false,(859357/1000000)⟩, ⟨22,5,false,(436723/500000)⟩, ⟨23,12,true,(3891/31250)⟩, ⟨24,1,true,(3891/31250)⟩, ⟨25,4,true,(133247/250000)⟩, ⟨26,0,false,(22959/50000)⟩, ⟨27,1,false,(203727/500000)⟩, ⟨27,3,true,(8331/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126557/1000000),(22959/50000)), ((3891/31250),(203727/500000)), ((550467/1000000),(859357/1000000)), ((8331/15625),(39389/50000)), ((133247/250000),(859357/1000000)), ((8331/15625),(436723/500000)), ((15203/31250),(168613/200000)), ((43901/200000),(270173/500000)), ((22207/125000),(137367/250000)), ((156497/250000),(42313/50000)), ((794543/1000000),1), ((126557/1000000),(469101/1000000)), ((3891/31250),(134983/250000)), ((827749/1000000),1)]
def cutGroup8 : List Cut := [⟨28,8,false,(137367/250000)⟩, ⟨29,5,true,(8331/15625)⟩, ⟨0,0,true,(126557/1000000)⟩, ⟨2,2,true,(550467/1000000)⟩, ⟨3,10,true,(794543/1000000)⟩, ⟨4,12,false,(134983/250000)⟩, ⟨6,11,true,(126557/1000000)⟩, ⟨7,11,false,(469101/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126557/1000000),(22959/50000)), ((3891/31250),(203727/500000)), ((550467/1000000),(859357/1000000)), ((8331/15625),(393697/500000)), ((133247/250000),(859357/1000000)), ((8331/15625),(436723/500000)), ((60843/125000),(418881/500000)), ((219557/1000000),(270173/500000)), ((88849/500000),(137367/250000)), ((78273/125000),(13221/15625)), ((794543/1000000),1), ((126557/1000000),(469101/1000000)), ((3891/31250),(134983/250000)), ((165589/200000),1)]
def cutGroup9 : List Cut := [⟨9,3,false,(393697/500000)⟩, ⟨10,13,true,(165589/200000)⟩, ⟨13,6,false,(418881/500000)⟩, ⟨14,9,false,(13221/15625)⟩, ⟨15,9,true,(78273/125000)⟩, ⟨16,7,true,(219557/1000000)⟩, ⟨17,8,true,(88849/500000)⟩, ⟨18,6,true,(60843/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((126557/1000000),(459123/1000000)), ((3891/31250),(203573/500000)), ((550467/1000000),(85927/100000)), ((1333/2500),(393697/500000)), ((8331/15625),(85927/100000)), ((8331/15625),(218357/250000)), ((60843/125000),(418881/500000)), ((219557/1000000),(107051/200000)), ((88849/500000),(137367/250000)), ((78273/125000),(13221/15625)), ((794543/1000000),1), ((126557/1000000),(469101/1000000)), ((3891/31250),(134983/250000)), ((165589/200000),1)]
def cutGroup10 : List Cut := [⟨18,7,false,(107051/200000)⟩, ⟨20,2,false,(85927/100000)⟩, ⟨21,4,false,(85927/100000)⟩, ⟨22,5,false,(218357/250000)⟩, ⟨25,4,true,(8331/15625)⟩, ⟨26,0,false,(459123/1000000)⟩, ⟨27,1,false,(203573/500000)⟩, ⟨27,3,true,(1333/2500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨28,8,false,(274673/500000)⟩, ⟨29,5,true,(1333/2500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpmmpm
