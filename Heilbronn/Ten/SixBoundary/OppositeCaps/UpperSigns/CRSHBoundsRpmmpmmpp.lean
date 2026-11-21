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

/-! The scalar contradiction of the CR/SH route BoundsRpmmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpmmpp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩]) ht5 (by rfl)
  let tb17 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,0) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb20 = some (Bracket.fact (6,2,9) false))
  let tb21 := (Bracket.fact (6,2,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (76042307598799/251000000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 9 true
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (76042307598799/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-76042307598799/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (261241060287/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-261241060287/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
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
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 77, 31], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [94, 84, 91, 88, 30], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [92, 76, 91, 80, 21], ⟨29, true, (243/2500)⟩⟩, ⟨.polynomial 3, [64, 50, 61, 53, 12], ⟨148, true, (69757/500000)⟩⟩, ⟨.polynomial 4, [91, 54, 87, 66, 12], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [74, 46, 71, 50, 8], ⟨127, true, (29791/250000)⟩⟩, ⟨.polynomial 6, [67, 47, 63, 51, 9], ⟨137, true, (155083/1000000)⟩⟩, ⟨.polynomial 7, [91, 45, 81, 54, 27], ⟨489, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (103239/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨29, true, (243/2500)⟩, ⟨13, true, (54497/500000)⟩, ⟨69, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 42, 82, 45, 27], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [90, 1, 83, 55, 31], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 10, [85, 1, 84, 42, 9], ⟨789, true, (109657/1000000)⟩⟩, ⟨.polynomial 11, [52, 99, 56, 98, 59, 9, 14], ⟨37, true, (74729/500000)⟩⟩, ⟨.polynomial 12, [48, 85, 65, 81, 68, 80, 26], ⟨136, true, (52511/500000)⟩⟩, ⟨.polynomial 13, [102, 66, 87, 84, 10, 67, 23], ⟨36, true, (93817/1000000)⟩⟩, ⟨.polynomial 14, [51, 100, 91, 70, 93, 67, 18], ⟨16, true, (112813/1000000)⟩⟩, ⟨.polynomial 15, [5, 100, 89, 64, 96, 58, 35], ⟨469, true, (719/6250)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (719/6250)⟩, ⟨16, true, (112813/1000000)⟩, ⟨36, true, (93817/1000000)⟩, ⟨136, true, (52511/500000)⟩, ⟨37, true, (74729/500000)⟩, ⟨789, true, (109657/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨689, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [103, 61, 99, 75, 14, 64, 24], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 17, [101, 57, 9, 100, 91, 67, 18], ⟨49, true, (148341/500000)⟩⟩, ⟨.polynomial 18, [110, 59, 87, 100, 108, 66, 41], ⟨257, true, (24819/250000)⟩⟩, ⟨.polynomial 19, [103, 55, 11, 4, 1, 56, 37], ⟨146, true, (16697/125000)⟩⟩, ⟨.polynomial 20, [104, 55, 12, 100, 94, 65, 42], ⟨178, true, (477/4000)⟩⟩, ⟨.polynomial 21, [53, 100, 96, 58, 97, 0, 21], ⟨67, true, (98357/1000000)⟩⟩, ⟨.polynomial 22, [5, 97, 64], ⟨49, true, (171287/500000)⟩⟩, ⟨.polynomial 23, [8, 100, 60], ⟨18, true, (298813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (298813/1000000)⟩, ⟨49, true, (171287/500000)⟩, ⟨67, true, (98357/1000000)⟩, ⟨178, true, (477/4000)⟩, ⟨146, true, (16697/125000)⟩, ⟨257, true, (24819/250000)⟩, ⟨49, true, (148341/500000)⟩, ⟨47, true, (78287/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [2, 99, 56], ⟨69, true, (284357/1000000)⟩⟩, ⟨.polynomial 25, [6, 19, 66], ⟨125, true, (3893/12500)⟩⟩, ⟨.polynomial 26, [86, 79, 10], ⟨349, true, (3763/12500)⟩⟩, ⟨.polynomial 27, [20, 78, 62], ⟨139, true, (341083/1000000)⟩⟩, ⟨.polynomial 28, [7, 63, 17], ⟨189, true, (321907/1000000)⟩⟩, ⟨.polynomial 29, [4, 57], ⟨269, true, (62183/500000)⟩⟩, ⟨.polynomial 30, [89, 39], ⟨357, true, (18841/125000)⟩⟩, ⟨.polynomial 31, [114], ⟨13, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨357, true, (18841/125000)⟩, ⟨269, true, (62183/500000)⟩, ⟨189, true, (321907/1000000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨349, true, (3763/12500)⟩, ⟨125, true, (3893/12500)⟩, ⟨69, true, (284357/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 93, 118, 19, 113, 26, 78], ⟨167, true, (99987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,4, true⟩, [59, 85, 109, 22, 64, 107, 48], ⟨247, false, (93551/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 76, 115, 117, 119, 82, 31], ⟨478, true, (125763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [55, 73, 113, 21, 114, 54], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [56, 74, 114, 22, 32, 87, 84], ⟨456, true, (26033/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [57, 75, 115, 23, 21, 83, 2], ⟨467, true, (661/6250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [58, 76, 116, 24, 16, 83, 31], ⟨469, true, (77253/500000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (77253/500000)⟩, ⟨467, true, (661/6250)⟩, ⟨456, true, (26033/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨478, true, (125763/1000000)⟩, ⟨247, false, (93551/125000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨134, false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, true, (77253/500000)⟩, ⟨467, true, (661/6250)⟩, ⟨456, true, (26033/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨478, true, (125763/1000000)⟩, ⟨247, false, (93551/125000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨357, true, (18841/125000)⟩, ⟨269, true, (62183/500000)⟩, ⟨189, true, (321907/1000000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨349, true, (3763/12500)⟩, ⟨125, true, (3893/12500)⟩, ⟨69, true, (284357/1000000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨49, true, (171287/500000)⟩, ⟨146, true, (16697/125000)⟩, ⟨257, true, (24819/250000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨136, true, (52511/500000)⟩, ⟨589, true, (55607/500000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 25, 27, 30, 32, 33, 34, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 72, 73, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 130, 131, 132, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [42, 52, 84, 20, 82, 11], ⟨689, true, (3921/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [6, 2, 75, 78, 80, 69, 65], ⟨368, true, (116113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [39, 2, 12, 79, 36, 28], ⟨169, false, (513463/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [39, 58, 28, 22, 43, 36, 10], ⟨347, false, (678651/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [39, 56, 77, 79, 80, 63, 8], ⟨467, true, (117239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 23, 26, 75, 102, 101, 99], ⟨26, true, (120093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [2, 1, 72, 76, 86, 84, 31], ⟨126, true, (143013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [39, 62, 31, 16, 38, 37], ⟨378, false, (577921/1000000)⟩⟩]
def state5 : List Endpoint := [⟨378, false, (577921/1000000)⟩, ⟨126, true, (143013/1000000)⟩, ⟨26, true, (120093/1000000)⟩, ⟨467, true, (117239/1000000)⟩, ⟨347, false, (678651/1000000)⟩, ⟨169, false, (513463/1000000)⟩, ⟨368, true, (116113/1000000)⟩, ⟨689, true, (3921/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [38, 60, 6, 29, 77, 67, 12], ⟨467, true, (7691/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [39, 61, 7, 30, 22, 67, 32], ⟨469, true, (39869/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [39, 61, 73, 34, 82, 72, 70], ⟨457, true, (122181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [3, 61, 9, 77, 19, 97, 27], ⟨16, true, (156051/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [39, 67, 71, 1, 108, 107, 106], ⟨27, true, (17031/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 68, 72, 2, 106, 105, 21], ⟨37, true, (64057/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [41, 69, 73, 3, 53, 52], ⟨247, false, (352049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [42, 70, 74, 4, 93, 29], ⟨127, true, (6027/50000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (6027/50000)⟩, ⟨247, false, (352049/500000)⟩, ⟨37, true, (64057/200000)⟩, ⟨27, true, (17031/125000)⟩, ⟨16, true, (156051/1000000)⟩, ⟨457, true, (122181/1000000)⟩, ⟨469, true, (39869/250000)⟩, ⟨467, true, (7691/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 71, 75, 5, 49, 23], ⟨347, false, (281707/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 68, 73, 76, 108, 5, 32], ⟨67, true, (1683/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 69, 74, 77, 108, 34, 100], ⟨78, true, (43771/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 70, 75, 78, 76, 71, 18], ⟨678, true, (49157/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [17, 69, 71, 26, 82, 22, 80], ⟨457, true, (6671/50000)⟩⟩, ⟨.polynomial 33, [117, 60], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 34, [112, 64], ⟨148, true, (20677/125000)⟩⟩, ⟨.polynomial 35, [17, 114, 100], ⟨24, true, (306093/1000000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (306093/1000000)⟩, ⟨148, true, (20677/125000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (6671/50000)⟩, ⟨678, true, (49157/500000)⟩, ⟨78, true, (43771/125000)⟩, ⟨67, true, (1683/12500)⟩, ⟨347, false, (281707/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨24, true, (306093/1000000)⟩, ⟨148, true, (20677/125000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (6671/50000)⟩, ⟨678, true, (49157/500000)⟩, ⟨78, true, (43771/125000)⟩, ⟨67, true, (1683/12500)⟩, ⟨347, false, (281707/500000)⟩, ⟨127, true, (6027/50000)⟩, ⟨247, false, (352049/500000)⟩, ⟨37, true, (64057/200000)⟩, ⟨27, true, (17031/125000)⟩, ⟨16, true, (156051/1000000)⟩, ⟨469, true, (39869/250000)⟩, ⟨467, true, (7691/62500)⟩, ⟨378, false, (577921/1000000)⟩, ⟨126, true, (143013/1000000)⟩, ⟨368, true, (116113/1000000)⟩, ⟨689, true, (3921/31250)⟩, ⟨69, false, (1297/2000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨49, true, (171287/500000)⟩, ⟨257, true, (24819/250000)⟩, ⟨136, true, (52511/500000)⟩, ⟨589, true, (55607/500000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 22, 23, 27, 30, 31, 32, 36, 41, 43, 45, 46, 50, 51, 52, 54, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [10, 73, 58], ⟨39, true, (101257/200000)⟩⟩, ⟨.polynomial 37, [13, 75, 50], ⟨18, true, (342051/1000000)⟩⟩, ⟨.polynomial 38, [8, 75, 49], ⟨69, true, (1002/3125)⟩⟩, ⟨.polynomial 39, [71, 70, 17], ⟨247, true, (4829/15625)⟩⟩, ⟨.polynomial 40, [29, 12, 56], ⟨125, true, (19551/62500)⟩⟩, ⟨.polynomial 41, [68, 65, 19], ⟨347, true, (4829/15625)⟩⟩, ⟨.polynomial 42, [69, 65, 19], ⟨349, true, (86369/250000)⟩⟩, ⟨.polynomial 43, [33, 24, 56], ⟨138, true, (62827/200000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (62827/200000)⟩, ⟨349, true, (86369/250000)⟩, ⟨347, true, (4829/15625)⟩, ⟨125, true, (19551/62500)⟩, ⟨247, true, (4829/15625)⟩, ⟨69, true, (1002/3125)⟩, ⟨18, true, (342051/1000000)⟩, ⟨39, true, (101257/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [68, 25, 12], ⟨378, true, (307427/1000000)⟩⟩, ⟨.polynomial 45, [26, 68, 27], ⟨389, true, (66917/200000)⟩⟩, ⟨.polynomial 46, [13, 65, 62], ⟨145, true, (15971/50000)⟩⟩, ⟨.polynomial 47, [31, 59, 58], ⟨169, true, (285987/1000000)⟩⟩, ⟨.polynomial 48, [96, 4, 34, 82, 58], ⟨123, true, (1961/20000)⟩⟩, ⟨.polynomial 49, [97, 4, 23, 83, 59], ⟨237, true, (51883/500000)⟩⟩, ⟨.polynomial 50, [98, 4, 13, 84, 60], ⟨239, true, (139003/1000000)⟩⟩, ⟨.polynomial 4, [97, 4, 94, 80, 47], ⟨45, true, (232341/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (232341/1000000)⟩, ⟨239, true, (139003/1000000)⟩, ⟨237, true, (51883/500000)⟩, ⟨123, true, (1961/20000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨145, true, (15971/50000)⟩, ⟨389, true, (66917/200000)⟩, ⟨378, true, (307427/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [85, 68, 11, 71, 45], ⟨127, true, (120763/1000000)⟩⟩, ⟨.polynomial 7, [97, 44, 89, 74, 58], ⟨489, true, (109037/1000000)⟩⟩, ⟨.polynomial 9, [95, 0, 90, 74, 61], ⟨589, true, (113141/1000000)⟩⟩, ⟨.polynomial 51, [78, 19, 16, 90, 18, 87, 55], ⟨36, true, (60109/500000)⟩⟩, ⟨.polynomial 12, [8, 91, 79, 89, 43, 88, 56], ⟨136, true, (112351/1000000)⟩⟩, ⟨.polynomial 52, [21, 81, 89, 31, 102, 7, 28], ⟨26, true, (120521/1000000)⟩⟩, ⟨.polynomial 14, [71, 21, 96, 45, 20, 81, 52], ⟨16, true, (20039/125000)⟩⟩, ⟨.polynomial 16, [105, 78, 102, 17, 45, 26, 55], ⟨47, true, (98523/500000)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (98523/500000)⟩, ⟨16, true, (20039/125000)⟩, ⟨26, true, (120521/1000000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨36, true, (60109/500000)⟩, ⟨589, true, (113141/1000000)⟩, ⟨489, true, (109037/1000000)⟩, ⟨127, true, (120763/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [18, 75, 82, 13, 17, 76, 56], ⟨479, true, (5167/50000)⟩⟩, ⟨.polynomial 18, [25, 77, 94, 103, 108, 28, 69], ⟨257, true, (53807/500000)⟩⟩, ⟨.polynomial 19, [106, 14, 8, 3, 50, 75, 65], ⟨146, true, (5893/40000)⟩⟩, ⟨.polynomial 54, [92, 76, 16, 44, 88, 80, 48], ⟨568, true, (33923/250000)⟩⟩, ⟨.polynomial 55, [82, 45, 51, 81, 21, 77, 49], ⟨689, true, (8343/62500)⟩⟩, ⟨.polynomial 56, [7, 110, 97], ⟨24, true, (306521/1000000)⟩⟩, ⟨.polynomial 57, [10, 111, 93], ⟨34, true, (153109/500000)⟩⟩, ⟨.polynomial 22, [7, 104, 6], ⟨49, true, (196693/500000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (196693/500000)⟩, ⟨34, true, (153109/500000)⟩, ⟨24, true, (306521/1000000)⟩, ⟨689, true, (8343/62500)⟩, ⟨568, true, (33923/250000)⟩, ⟨146, true, (5893/40000)⟩, ⟨257, true, (53807/500000)⟩, ⟨479, true, (5167/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [9, 106, 81], ⟨18, true, (43289/125000)⟩⟩, ⟨.polynomial 25, [7, 16, 85], ⟨125, true, (321377/1000000)⟩⟩, ⟨.polynomial 58, [89, 9, 82], ⟨149, true, (14467/50000)⟩⟩, ⟨.polynomial 32, [24], ⟨134, false, (34029/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 88, 112, 114, 116, 93, 37], ⟨478, true, (129413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [77, 86, 111, 14, 21, 26, 94], ⟨456, true, (69087/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [57, 85, 111, 44, 110, 9], ⟨789, true, (29667/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [78, 10, 36, 113, 123, 109, 24], ⟨236, true, (97881/1000000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (97881/1000000)⟩, ⟨789, true, (29667/250000)⟩, ⟨456, true, (69087/500000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨134, false, (34029/50000)⟩, ⟨149, true, (14467/50000)⟩, ⟨125, true, (321377/1000000)⟩, ⟨18, true, (43289/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [79, 1, 113, 45, 124, 110, 25], ⟨237, true, (55689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 14, 57, 109, 75, 69], ⟨169, false, (102661/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 56, 109, 110, 112, 104, 33], ⟨368, true, (60661/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [78, 92, 109, 59, 39, 98, 6], ⟨467, true, (123143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [51, 0, 104, 107, 128, 14, 55], ⟨26, true, (135383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [52, 1, 105, 108, 32, 114, 28], ⟨126, true, (15689/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [77, 95, 3, 25, 40, 101, 9], ⟨467, true, (128049/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [78, 96, 4, 26, 40, 12, 29], ⟨469, true, (172607/1000000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (172607/1000000)⟩, ⟨467, true, (128049/1000000)⟩, ⟨126, true, (15689/100000)⟩, ⟨26, true, (135383/1000000)⟩, ⟨467, true, (123143/1000000)⟩, ⟨368, true, (60661/500000)⟩, ⟨169, false, (102661/200000)⟩, ⟨237, true, (55689/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨469, true, (172607/1000000)⟩, ⟨467, true, (128049/1000000)⟩, ⟨126, true, (15689/100000)⟩, ⟨26, true, (135383/1000000)⟩, ⟨368, true, (60661/500000)⟩, ⟨169, false, (102661/200000)⟩, ⟨237, true, (55689/500000)⟩, ⟨236, true, (97881/1000000)⟩, ⟨456, true, (69087/500000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨134, false, (34029/50000)⟩, ⟨149, true, (14467/50000)⟩, ⟨125, true, (321377/1000000)⟩, ⟨18, true, (43289/125000)⟩, ⟨49, true, (196693/500000)⟩, ⟨34, true, (153109/500000)⟩, ⟨24, true, (306521/1000000)⟩, ⟨689, true, (8343/62500)⟩, ⟨568, true, (33923/250000)⟩, ⟨146, true, (5893/40000)⟩, ⟨257, true, (53807/500000)⟩, ⟨479, true, (5167/50000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨589, true, (113141/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨145, true, (15971/50000)⟩, ⟨69, true, (1002/3125)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (6671/50000)⟩, ⟨678, true, (49157/500000)⟩, ⟨247, false, (352049/500000)⟩, ⟨378, false, (577921/1000000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 29, 36, 37, 45, 50, 51, 52, 57, 63, 68, 70, 71, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [31, 29, 4, 65, 33, 79, 13], ⟨16, true, (33081/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [37, 59, 61, 29, 17, 28, 87], ⟨27, true, (70457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 60, 62, 30, 17, 87, 35], ⟨37, true, (81017/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [39, 61, 63, 31, 75, 15], ⟨127, true, (122151/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [40, 62, 64, 32, 44, 14], ⟨347, false, (67013/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [41, 63, 65, 33, 64, 23, 60], ⟨678, true, (99923/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 60, 27, 66, 90, 5, 32], ⟨67, true, (143427/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [42, 61, 28, 67, 90, 20, 82], ⟨78, true, (359167/1000000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (359167/1000000)⟩, ⟨67, true, (143427/1000000)⟩, ⟨678, true, (99923/1000000)⟩, ⟨347, false, (67013/125000)⟩, ⟨127, true, (122151/1000000)⟩, ⟨37, true, (81017/250000)⟩, ⟨27, true, (70457/500000)⟩, ⟨16, true, (33081/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 61, 62, 40, 33, 16, 69], ⟨457, true, (142207/1000000)⟩⟩, ⟨.polynomial 33, [25, 53], ⟨25, true, (48043/250000)⟩⟩, ⟨.polynomial 35, [13, 94, 81], ⟨24, true, (321383/1000000)⟩⟩, ⟨.polynomial 36, [8, 87, 74], ⟨39, true, (127517/250000)⟩⟩, ⟨.polynomial 37, [11, 89, 67], ⟨18, true, (70281/200000)⟩⟩, ⟨.polynomial 38, [6, 89, 66], ⟨69, true, (329427/1000000)⟩⟩, ⟨.polynomial 40, [34, 10, 72], ⟨125, true, (64553/200000)⟩⟩, ⟨.polynomial 41, [83, 80, 16], ⟨347, true, (314049/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (314049/1000000)⟩, ⟨125, true, (64553/200000)⟩, ⟨69, true, (329427/1000000)⟩, ⟨18, true, (70281/200000)⟩, ⟨39, true, (127517/250000)⟩, ⟨24, true, (321383/1000000)⟩, ⟨25, true, (48043/250000)⟩, ⟨457, true, (142207/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [84, 80, 16], ⟨349, true, (358607/1000000)⟩⟩, ⟨.polynomial 43, [39, 21, 72], ⟨138, true, (326673/1000000)⟩⟩, ⟨.polynomial 44, [83, 22, 12], ⟨378, true, (62849/200000)⟩⟩, ⟨.polynomial 45, [23, 83, 36], ⟨389, true, (34781/100000)⟩⟩, ⟨.polynomial 46, [11, 80, 78], ⟨145, true, (328207/1000000)⟩⟩, ⟨.polynomial 48, [108, 3, 54, 94, 73], ⟨123, true, (100123/1000000)⟩⟩, ⟨.polynomial 50, [109, 2, 10, 95, 74], ⟨239, true, (28363/200000)⟩⟩, ⟨.polynomial 4, [108, 2, 105, 93, 62], ⟨45, true, (237651/1000000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (237651/1000000)⟩, ⟨239, true, (28363/200000)⟩, ⟨123, true, (100123/1000000)⟩, ⟨145, true, (328207/1000000)⟩, ⟨389, true, (34781/100000)⟩, ⟨378, true, (62849/200000)⟩, ⟨138, true, (326673/1000000)⟩, ⟨349, true, (358607/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 59, [57, 3, 106, 93, 63], ⟨14, true, (120127/500000)⟩⟩, ⟨.polynomial 5, [97, 83, 10, 85, 61], ⟨127, true, (15297/125000)⟩⟩, ⟨.polynomial 7, [109, 49, 101, 88, 73], ⟨489, true, (2193/20000)⟩⟩, ⟨.polynomial 9, [107, 0, 102, 88, 76], ⟨589, true, (22669/200000)⟩⟩, ⟨.polynomial 51, [92, 17, 14, 102, 16, 99, 70], ⟨36, true, (61587/500000)⟩⟩, ⟨.polynomial 60, [36, 89, 94, 101, 35, 48, 39], ⟨267, true, (9649/100000)⟩⟩, ⟨.polynomial 16, [115, 90, 112, 14, 63, 21, 69], ⟨47, true, (201433/1000000)⟩⟩, ⟨.polynomial 53, [15, 88, 94, 10, 14, 89, 70], ⟨479, true, (26549/250000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (26549/250000)⟩, ⟨47, true, (201433/1000000)⟩, ⟨267, true, (9649/100000)⟩, ⟨36, true, (61587/500000)⟩, ⟨589, true, (22669/200000)⟩, ⟨489, true, (2193/20000)⟩, ⟨127, true, (15297/125000)⟩, ⟨14, true, (120127/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [21, 90, 104, 113, 118, 23, 82], ⟨257, true, (27647/250000)⟩⟩, ⟨.polynomial 19, [116, 57, 6, 32, 47, 88, 78], ⟨146, true, (30693/200000)⟩⟩, ⟨.polynomial 54, [104, 89, 13, 38, 100, 93, 44], ⟨568, true, (73881/500000)⟩⟩, ⟨.polynomial 55, [46, 39, 69, 94, 18, 90, 45], ⟨689, true, (147189/1000000)⟩⟩, ⟨.polynomial 57, [7, 120, 104], ⟨34, true, (154587/500000)⟩⟩, ⟨.polynomial 22, [6, 113, 5], ⟨49, true, (400629/1000000)⟩⟩, ⟨.polynomial 61, [115, 83, 2], ⟨69, false, (318153/500000)⟩⟩, ⟨.polynomial 25, [6, 13, 97], ⟨125, true, (81491/250000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (81491/250000)⟩, ⟨69, false, (318153/500000)⟩, ⟨49, true, (400629/1000000)⟩, ⟨34, true, (154587/500000)⟩, ⟨689, true, (147189/1000000)⟩, ⟨568, true, (73881/500000)⟩, ⟨146, true, (30693/200000)⟩, ⟨257, true, (27647/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨125, true, (81491/250000)⟩, ⟨69, false, (318153/500000)⟩, ⟨49, true, (400629/1000000)⟩, ⟨34, true, (154587/500000)⟩, ⟨689, true, (147189/1000000)⟩, ⟨568, true, (73881/500000)⟩, ⟨146, true, (30693/200000)⟩, ⟨257, true, (27647/250000)⟩, ⟨479, true, (26549/250000)⟩, ⟨267, true, (9649/100000)⟩, ⟨589, true, (22669/200000)⟩, ⟨489, true, (2193/20000)⟩, ⟨127, true, (15297/125000)⟩, ⟨14, true, (120127/500000)⟩, ⟨45, true, (237651/1000000)⟩, ⟨239, true, (28363/200000)⟩, ⟨123, true, (100123/1000000)⟩, ⟨145, true, (328207/1000000)⟩, ⟨378, true, (62849/200000)⟩, ⟨349, true, (358607/1000000)⟩, ⟨347, true, (314049/1000000)⟩, ⟨69, true, (329427/1000000)⟩, ⟨18, true, (70281/200000)⟩, ⟨24, true, (321383/1000000)⟩, ⟨25, true, (48043/250000)⟩, ⟨457, true, (142207/1000000)⟩, ⟨78, true, (359167/1000000)⟩, ⟨67, true, (143427/1000000)⟩, ⟨347, false, (67013/125000)⟩, ⟨27, true, (70457/500000)⟩, ⟨16, true, (33081/200000)⟩, ⟨467, true, (128049/1000000)⟩, ⟨126, true, (15689/100000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 29, 30, 31, 32, 33, 35, 38, 39, 41, 42, 49, 62, 64, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [65, 8, 59], ⟨149, true, (73049/250000)⟩⟩, ⟨.polynomial 32, [18], ⟨134, false, (671793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [53, 62, 83, 32, 16, 19, 69], ⟨456, true, (27983/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 61, 83, 30, 82, 7], ⟨789, true, (1921/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [54, 8, 25, 85, 95, 81, 19], ⟨236, true, (98179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [55, 1, 85, 31, 96, 82, 20], ⟨237, true, (113003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 12, 38, 81, 52, 46], ⟨169, false, (513189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [43, 38, 16, 82, 84, 78, 25], ⟨368, true, (61111/500000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (61111/500000)⟩, ⟨169, false, (513189/1000000)⟩, ⟨237, true, (113003/1000000)⟩, ⟨236, true, (98179/1000000)⟩, ⟨789, true, (1921/15625)⟩, ⟨456, true, (27983/200000)⟩, ⟨134, false, (671793/1000000)⟩, ⟨149, true, (73049/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [36, 39, 78, 80, 99, 31, 37], ⟨26, true, (14093/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [37, 40, 79, 81, 25, 85, 21], ⟨126, true, (161521/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [53, 70, 2, 44, 30, 75, 43], ⟨467, true, (64361/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [54, 71, 3, 45, 30, 10, 22], ⟨469, true, (8777/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [54, 16, 81, 4, 50, 34, 94], ⟨16, true, (33501/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [54, 76, 78, 38, 36, 37, 103], ⟨27, true, (146123/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 77, 79, 39, 17, 103, 52], ⟨37, true, (324547/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [56, 78, 80, 40, 91, 15], ⟨127, true, (24579/200000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (24579/200000)⟩, ⟨37, true, (324547/1000000)⟩, ⟨27, true, (146123/1000000)⟩, ⟨16, true, (33501/200000)⟩, ⟨469, true, (8777/50000)⟩, ⟨467, true, (64361/500000)⟩, ⟨126, true, (161521/1000000)⟩, ⟨26, true, (14093/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [57, 79, 81, 41, 61, 14], ⟨347, false, (66271/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 80, 82, 42, 81, 22, 77], ⟨678, true, (101881/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [58, 77, 26, 83, 106, 5, 39], ⟨67, true, (72811/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 78, 27, 84, 106, 41, 98], ⟨78, true, (360457/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 78, 79, 57, 37, 17, 86], ⟨457, true, (72063/500000)⟩⟩, ⟨.polynomial 33, [44, 70], ⟨25, true, (201489/1000000)⟩⟩, ⟨.polynomial 35, [13, 110, 97], ⟨24, true, (32693/100000)⟩⟩, ⟨.polynomial 36, [8, 103, 91], ⟨39, true, (510547/1000000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (510547/1000000)⟩, ⟨24, true, (32693/100000)⟩, ⟨25, true, (201489/1000000)⟩, ⟨457, true, (72063/500000)⟩, ⟨78, true, (360457/1000000)⟩, ⟨67, true, (72811/500000)⟩, ⟨678, true, (101881/1000000)⟩, ⟨347, false, (66271/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨39, true, (510547/1000000)⟩, ⟨24, true, (32693/100000)⟩, ⟨25, true, (201489/1000000)⟩, ⟨457, true, (72063/500000)⟩, ⟨78, true, (360457/1000000)⟩, ⟨67, true, (72811/500000)⟩, ⟨678, true, (101881/1000000)⟩, ⟨347, false, (66271/125000)⟩, ⟨127, true, (24579/200000)⟩, ⟨27, true, (146123/1000000)⟩, ⟨16, true, (33501/200000)⟩, ⟨469, true, (8777/50000)⟩, ⟨467, true, (64361/500000)⟩, ⟨126, true, (161521/1000000)⟩, ⟨368, true, (61111/500000)⟩, ⟨237, true, (113003/1000000)⟩, ⟨236, true, (98179/1000000)⟩, ⟨134, false, (671793/1000000)⟩, ⟨149, true, (73049/250000)⟩, ⟨49, true, (400629/1000000)⟩, ⟨689, true, (147189/1000000)⟩, ⟨146, true, (30693/200000)⟩, ⟨257, true, (27647/250000)⟩, ⟨589, true, (22669/200000)⟩, ⟨14, true, (120127/500000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 22, 23, 26, 28, 30, 31, 34, 37, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [10, 72, 51], ⟨18, true, (70701/200000)⟩⟩, ⟨.polynomial 38, [6, 72, 50], ⟨69, true, (165811/500000)⟩⟩, ⟨.polynomial 40, [24, 10, 56], ⟨125, true, (326483/1000000)⟩⟩, ⟨.polynomial 41, [66, 64, 15], ⟨347, true, (157361/500000)⟩⟩, ⟨.polynomial 42, [67, 64, 15], ⟨349, true, (18077/50000)⟩⟩, ⟨.polynomial 43, [30, 19, 56], ⟨138, true, (327573/1000000)⟩⟩, ⟨.polynomial 44, [67, 20, 12], ⟨378, true, (317103/1000000)⟩⟩, ⟨.polynomial 45, [21, 67, 27], ⟨389, true, (362411/1000000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (362411/1000000)⟩, ⟨378, true, (317103/1000000)⟩, ⟨138, true, (327573/1000000)⟩, ⟨349, true, (18077/50000)⟩, ⟨347, true, (157361/500000)⟩, ⟨125, true, (326483/1000000)⟩, ⟨69, true, (165811/500000)⟩, ⟨18, true, (70701/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 46, [11, 64, 62], ⟨145, true, (165063/500000)⟩⟩, ⟨.polynomial 48, [91, 3, 38, 77, 57], ⟨123, true, (6267/62500)⟩⟩, ⟨.polynomial 50, [92, 2, 10, 78, 58], ⟨239, true, (144307/1000000)⟩⟩, ⟨.polynomial 62, [35, 69, 89, 2, 58], ⟨148, true, (165867/1000000)⟩⟩, ⟨.polynomial 4, [92, 3, 89, 77, 47], ⟨45, true, (23881/100000)⟩⟩, ⟨.polynomial 59, [42, 4, 90, 77, 48], ⟨14, true, (48173/200000)⟩⟩, ⟨.polynomial 5, [81, 68, 11, 70, 46], ⟨127, true, (122979/1000000)⟩⟩, ⟨.polynomial 7, [93, 38, 85, 73, 58], ⟨489, true, (21943/200000)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (21943/200000)⟩, ⟨127, true, (122979/1000000)⟩, ⟨14, true, (48173/200000)⟩, ⟨45, true, (23881/100000)⟩, ⟨148, true, (165867/1000000)⟩, ⟨239, true, (144307/1000000)⟩, ⟨123, true, (6267/62500)⟩, ⟨145, true, (165063/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 9, [91, 0, 86, 73, 61], ⟨589, true, (113367/1000000)⟩⟩, ⟨.polynomial 51, [77, 18, 15, 86, 17, 83, 55], ⟨36, true, (62023/500000)⟩⟩, ⟨.polynomial 60, [34, 74, 79, 85, 33, 39, 35], ⟨267, true, (49591/500000)⟩⟩, ⟨.polynomial 16, [99, 75, 96, 15, 48, 22, 54], ⟨47, true, (101129/500000)⟩⟩, ⟨.polynomial 53, [16, 73, 79, 11, 15, 74, 55], ⟨479, true, (53391/500000)⟩⟩, ⟨.polynomial 18, [22, 75, 88, 97, 102, 24, 67], ⟨257, true, (11151/100000)⟩⟩, ⟨.polynomial 19, [100, 48, 6, 32, 41, 73, 63], ⟨146, true, (154509/1000000)⟩⟩, ⟨.polynomial 55, [41, 37, 53, 78, 18, 74, 40], ⟨689, true, (37607/250000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (37607/250000)⟩, ⟨146, true, (154509/1000000)⟩, ⟨257, true, (11151/100000)⟩, ⟨479, true, (53391/500000)⟩, ⟨47, true, (101129/500000)⟩, ⟨267, true, (49591/500000)⟩, ⟨36, true, (62023/500000)⟩, ⟨589, true, (113367/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [6, 103, 87], ⟨34, true, (155023/500000)⟩⟩, ⟨.polynomial 22, [5, 96, 4], ⟨49, true, (10051/25000)⟩⟩, ⟨.polynomial 61, [98, 67, 2], ⟨69, false, (633067/1000000)⟩⟩, ⟨.polynomial 25, [5, 12, 81], ⟨125, true, (327489/1000000)⟩⟩, ⟨.polynomial 58, [84, 7, 78], ⟨149, true, (146391/500000)⟩⟩, ⟨.polynomial 32, [20], ⟨134, false, (334937/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 84, 104, 106, 108, 88, 18], ⟨478, true, (129477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 82, 103, 41, 18, 22, 89], ⟨456, true, (28059/200000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (28059/200000)⟩, ⟨478, true, (129477/1000000)⟩, ⟨134, false, (334937/500000)⟩, ⟨149, true, (146391/500000)⟩, ⟨125, true, (327489/1000000)⟩, ⟨69, false, (633067/1000000)⟩, ⟨49, true, (10051/25000)⟩, ⟨34, true, (155023/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 81, 103, 37, 102, 8], ⟨789, true, (124049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 9, 31, 105, 115, 101, 22], ⟨236, true, (98443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [75, 1, 105, 38, 116, 102, 23], ⟨237, true, (114099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [74, 12, 48, 101, 72, 66], ⟨169, false, (10263/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 48, 17, 102, 104, 98, 29], ⟨368, true, (613/5000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [44, 49, 98, 100, 119, 38, 46], ⟨26, true, (143353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [45, 50, 99, 101, 28, 105, 23], ⟨126, true, (162411/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [73, 90, 2, 64, 35, 95, 8], ⟨467, true, (128823/1000000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (128823/1000000)⟩, ⟨126, true, (162411/1000000)⟩, ⟨26, true, (143353/1000000)⟩, ⟨368, true, (613/5000)⟩, ⟨169, false, (10263/20000)⟩, ⟨237, true, (114099/1000000)⟩, ⟨236, true, (98443/1000000)⟩, ⟨789, true, (124049/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨467, true, (128823/1000000)⟩, ⟨126, true, (162411/1000000)⟩, ⟨26, true, (143353/1000000)⟩, ⟨368, true, (613/5000)⟩, ⟨169, false, (10263/20000)⟩, ⟨237, true, (114099/1000000)⟩, ⟨236, true, (98443/1000000)⟩, ⟨456, true, (28059/200000)⟩, ⟨134, false, (334937/500000)⟩, ⟨149, true, (146391/500000)⟩, ⟨125, true, (327489/1000000)⟩, ⟨49, true, (10051/25000)⟩, ⟨34, true, (155023/500000)⟩, ⟨689, true, (37607/250000)⟩, ⟨146, true, (154509/1000000)⟩, ⟨257, true, (11151/100000)⟩, ⟨479, true, (53391/500000)⟩, ⟨589, true, (113367/1000000)⟩, ⟨489, true, (21943/200000)⟩, ⟨14, true, (48173/200000)⟩, ⟨145, true, (165063/500000)⟩, ⟨349, true, (18077/50000)⟩, ⟨69, true, (165811/500000)⟩, ⟨18, true, (70701/200000)⟩, ⟨24, true, (32693/100000)⟩, ⟨25, true, (201489/1000000)⟩, ⟨457, true, (72063/500000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 23, 24, 26, 31, 35, 38, 39, 41, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [36, 53, 3, 27, 21, 9, 18], ⟨469, true, (22023/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [36, 14, 63, 4, 32, 24, 76], ⟨16, true, (168661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 58, 60, 28, 26, 27, 85], ⟨27, true, (148533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 59, 61, 29, 15, 85, 34], ⟨37, true, (324689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [38, 60, 62, 30, 73, 14], ⟨127, true, (61571/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 61, 63, 31, 43, 13], ⟨347, false, (528871/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [39, 58, 22, 64, 87, 4, 28], ⟨67, true, (5851/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [40, 59, 23, 65, 87, 30, 79], ⟨78, true, (360927/1000000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (360927/1000000)⟩, ⟨67, true, (5851/40000)⟩, ⟨347, false, (528871/1000000)⟩, ⟨127, true, (61571/500000)⟩, ⟨37, true, (324689/1000000)⟩, ⟨27, true, (148533/1000000)⟩, ⟨16, true, (168661/1000000)⟩, ⟨469, true, (22023/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 60, 24, 66, 65, 61, 21], ⟨678, true, (102399/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 60, 61, 39, 29, 16, 68], ⟨457, true, (72273/500000)⟩⟩, ⟨.polynomial 33, [34, 52], ⟨25, true, (204967/1000000)⟩⟩, ⟨.polynomial 35, [13, 92, 79], ⟨24, true, (329353/1000000)⟩⟩, ⟨.polynomial 36, [8, 85, 73], ⟨39, true, (510689/1000000)⟩⟩, ⟨.polynomial 37, [11, 87, 66], ⟨18, true, (354661/1000000)⟩⟩, ⟨.polynomial 38, [7, 87, 65], ⟨69, true, (13291/40000)⟩⟩, ⟨.polynomial 40, [30, 10, 71], ⟨125, true, (81913/250000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (81913/250000)⟩, ⟨69, true, (13291/40000)⟩, ⟨18, true, (354661/1000000)⟩, ⟨39, true, (510689/1000000)⟩, ⟨24, true, (329353/1000000)⟩, ⟨25, true, (204967/1000000)⟩, ⟨457, true, (72273/500000)⟩, ⟨678, true, (102399/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [81, 79, 16], ⟨347, true, (314823/1000000)⟩⟩, ⟨.polynomial 42, [82, 79, 16], ⟨349, true, (45273/125000)⟩⟩, ⟨.polynomial 43, [45, 21, 71], ⟨138, true, (327951/1000000)⟩⟩, ⟨.polynomial 44, [82, 22, 10], ⟨378, true, (317999/1000000)⟩⟩, ⟨.polynomial 45, [23, 82, 33], ⟨389, true, (91507/250000)⟩⟩, ⟨.polynomial 46, [11, 79, 77], ⟨145, true, (165273/500000)⟩⟩, ⟨.polynomial 48, [106, 3, 53, 92, 72], ⟨123, true, (50167/500000)⟩⟩, ⟨.polynomial 50, [107, 2, 10, 93, 73], ⟨239, true, (144929/1000000)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (144929/1000000)⟩, ⟨123, true, (50167/500000)⟩, ⟨145, true, (165273/500000)⟩, ⟨389, true, (91507/250000)⟩, ⟨378, true, (317999/1000000)⟩, ⟨138, true, (327951/1000000)⟩, ⟨349, true, (45273/125000)⟩, ⟨347, true, (314823/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [43, 84, 104, 2, 73], ⟨148, true, (166119/1000000)⟩⟩, ⟨.polynomial 4, [107, 3, 104, 92, 62], ⟨45, true, (29883/125000)⟩⟩, ⟨.polynomial 59, [57, 4, 105, 92, 63], ⟨14, true, (240999/1000000)⟩⟩, ⟨.polynomial 5, [96, 83, 11, 85, 61], ⟨127, true, (123169/1000000)⟩⟩, ⟨.polynomial 7, [108, 45, 100, 88, 73], ⟨489, true, (54861/500000)⟩⟩, ⟨.polynomial 9, [106, 0, 101, 88, 76], ⟨589, true, (113369/1000000)⟩⟩, ⟨.polynomial 51, [92, 18, 15, 101, 17, 98, 70], ⟨36, true, (31097/250000)⟩⟩, ⟨.polynomial 60, [37, 89, 94, 100, 36, 45, 39], ⟨267, true, (24983/250000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (24983/250000)⟩, ⟨36, true, (31097/250000)⟩, ⟨589, true, (113369/1000000)⟩, ⟨489, true, (54861/500000)⟩, ⟨127, true, (123169/1000000)⟩, ⟨14, true, (240999/1000000)⟩, ⟨45, true, (29883/125000)⟩, ⟨148, true, (166119/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨267, true, (24983/250000)⟩, ⟨36, true, (31097/250000)⟩, ⟨589, true, (113369/1000000)⟩, ⟨489, true, (54861/500000)⟩, ⟨127, true, (123169/1000000)⟩, ⟨14, true, (240999/1000000)⟩, ⟨45, true, (29883/125000)⟩, ⟨148, true, (166119/1000000)⟩, ⟨239, true, (144929/1000000)⟩, ⟨123, true, (50167/500000)⟩, ⟨145, true, (165273/500000)⟩, ⟨378, true, (317999/1000000)⟩, ⟨349, true, (45273/125000)⟩, ⟨347, true, (314823/1000000)⟩, ⟨69, true, (13291/40000)⟩, ⟨18, true, (354661/1000000)⟩, ⟨24, true, (329353/1000000)⟩, ⟨25, true, (204967/1000000)⟩, ⟨457, true, (72273/500000)⟩, ⟨78, true, (360927/1000000)⟩, ⟨67, true, (5851/40000)⟩, ⟨347, false, (528871/1000000)⟩, ⟨27, true, (148533/1000000)⟩, ⟨16, true, (168661/1000000)⟩, ⟨467, true, (128823/1000000)⟩, ⟨126, true, (162411/1000000)⟩, ⟨368, true, (613/5000)⟩, ⟨134, false, (334937/500000)⟩, ⟨149, true, (146391/500000)⟩, ⟨49, true, (10051/25000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 29, 30, 32, 33, 35, 40, 41, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [82, 59, 79, 13, 34, 18, 40], ⟨47, true, (202423/1000000)⟩⟩, ⟨.polynomial 53, [14, 57, 63, 11, 13, 58, 41], ⟨479, true, (21381/200000)⟩⟩, ⟨.polynomial 18, [18, 59, 71, 80, 85, 20, 51], ⟨257, true, (111861/1000000)⟩⟩, ⟨.polynomial 19, [83, 34, 6, 26, 32, 57, 48], ⟨146, true, (30961/200000)⟩⟩, ⟨.polynomial 55, [32, 30, 39, 62, 16, 58, 31], ⟨689, true, (7561/50000)⟩⟩, ⟨.polynomial 57, [6, 86, 71], ⟨34, true, (77597/250000)⟩⟩, ⟨.polynomial 22, [5, 79, 4], ⟨49, true, (50291/125000)⟩⟩, ⟨.polynomial 61, [81, 52, 2], ⟨69, false, (25291/40000)⟩⟩]
def state31 : List Endpoint := [⟨69, false, (25291/40000)⟩, ⟨49, true, (50291/125000)⟩, ⟨34, true, (77597/250000)⟩, ⟨689, true, (7561/50000)⟩, ⟨146, true, (30961/200000)⟩, ⟨257, true, (111861/1000000)⟩, ⟨479, true, (21381/200000)⟩, ⟨47, true, (202423/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 25, [5, 12, 65], ⟨125, true, (32803/100000)⟩⟩, ⟨.polynomial 58, [68, 7, 62], ⟨149, true, (58581/200000)⟩⟩, ⟨.polynomial 32, [20], ⟨134, false, (334727/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 68, 87, 89, 91, 72, 18], ⟨478, true, (16189/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [58, 66, 86, 35, 18, 22, 73], ⟨456, true, (70189/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 65, 86, 33, 85, 8], ⟨789, true, (124321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 9, 28, 88, 98, 84, 22], ⟨236, true, (98509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 1, 88, 34, 99, 85, 23], ⟨237, true, (114383/1000000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (114383/1000000)⟩, ⟨236, true, (98509/1000000)⟩, ⟨789, true, (124321/1000000)⟩, ⟨456, true, (70189/500000)⟩, ⟨478, true, (16189/125000)⟩, ⟨134, false, (334727/500000)⟩, ⟨149, true, (58581/200000)⟩, ⟨125, true, (32803/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [60, 12, 41, 84, 58, 52], ⟨169, false, (256571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 41, 17, 85, 87, 82, 28], ⟨368, true, (61359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [39, 42, 82, 84, 102, 34, 40], ⟨26, true, (144327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 43, 83, 85, 28, 88, 23], ⟨126, true, (162637/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [59, 74, 2, 50, 33, 79, 8], ⟨467, true, (128843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [60, 75, 3, 51, 33, 11, 24], ⟨469, true, (22041/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [60, 17, 85, 4, 56, 37, 97], ⟨16, true, (169031/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [60, 80, 82, 41, 39, 40, 106], ⟨27, true, (14949/100000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (14949/100000)⟩, ⟨16, true, (169031/1000000)⟩, ⟨469, true, (22041/125000)⟩, ⟨467, true, (128843/1000000)⟩, ⟨126, true, (162637/1000000)⟩, ⟨26, true, (144327/1000000)⟩, ⟨368, true, (61359/500000)⟩, ⟨169, false, (256571/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 81, 83, 42, 18, 106, 58], ⟨37, true, (40593/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [62, 82, 84, 43, 94, 16], ⟨127, true, (12323/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [63, 83, 85, 44, 67, 15], ⟨347, false, (528587/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 80, 25, 86, 108, 4, 41], ⟨67, true, (36617/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 81, 26, 87, 108, 43, 100], ⟨78, true, (9029/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 82, 27, 88, 87, 83, 24], ⟨678, true, (102529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 82, 83, 63, 40, 17, 90], ⟨457, true, (72319/500000)⟩⟩, ⟨.polynomial 35, [12, 112, 99], ⟨24, true, (330327/1000000)⟩⟩]
def state34 : List Endpoint := [⟨24, true, (330327/1000000)⟩, ⟨457, true, (72319/500000)⟩, ⟨678, true, (102529/1000000)⟩, ⟨78, true, (9029/25000)⟩, ⟨67, true, (36617/250000)⟩, ⟨347, false, (528587/1000000)⟩, ⟨127, true, (12323/100000)⟩, ⟨37, true, (40593/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨24, true, (330327/1000000)⟩, ⟨457, true, (72319/500000)⟩, ⟨678, true, (102529/1000000)⟩, ⟨78, true, (9029/25000)⟩, ⟨67, true, (36617/250000)⟩, ⟨347, false, (528587/1000000)⟩, ⟨127, true, (12323/100000)⟩, ⟨37, true, (40593/125000)⟩, ⟨27, true, (14949/100000)⟩, ⟨16, true, (169031/1000000)⟩, ⟨469, true, (22041/125000)⟩, ⟨467, true, (128843/1000000)⟩, ⟨126, true, (162637/1000000)⟩, ⟨368, true, (61359/500000)⟩, ⟨237, true, (114383/1000000)⟩, ⟨236, true, (98509/1000000)⟩, ⟨134, false, (334727/500000)⟩, ⟨149, true, (58581/200000)⟩, ⟨49, true, (50291/125000)⟩, ⟨689, true, (7561/50000)⟩, ⟨146, true, (30961/200000)⟩, ⟨257, true, (111861/1000000)⟩, ⟨589, true, (113369/1000000)⟩, ⟨14, true, (240999/1000000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 21, 22, 25, 27, 28, 29, 34, 37, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [7, 67, 56], ⟨39, true, (63843/125000)⟩⟩, ⟨.polynomial 37, [10, 69, 49], ⟨18, true, (355031/1000000)⟩⟩, ⟨.polynomial 38, [6, 69, 48], ⟨69, true, (83117/250000)⟩⟩, ⟨.polynomial 40, [24, 9, 54], ⟨125, true, (328091/1000000)⟩⟩, ⟨.polynomial 41, [64, 62, 15], ⟨347, true, (314843/1000000)⟩⟩, ⟨.polynomial 42, [65, 62, 15], ⟨349, true, (45291/125000)⟩⟩, ⟨.polynomial 44, [64, 19, 8], ⟨378, true, (318247/1000000)⟩⟩, ⟨.polynomial 45, [20, 64, 26], ⟨389, true, (183469/500000)⟩⟩]
def state35 : List Endpoint := [⟨389, true, (183469/500000)⟩, ⟨378, true, (318247/1000000)⟩, ⟨349, true, (45291/125000)⟩, ⟨347, true, (314843/1000000)⟩, ⟨125, true, (328091/1000000)⟩, ⟨69, true, (83117/250000)⟩, ⟨18, true, (355031/1000000)⟩, ⟨39, true, (63843/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [9, 61, 59], ⟨145, true, (165319/500000)⟩⟩, ⟨.polynomial 50, [87, 1, 8, 73, 54], ⟨239, true, (2267/15625)⟩⟩, ⟨.polynomial 62, [33, 65, 84, 1, 54], ⟨148, true, (6647/40000)⟩⟩, ⟨.polynomial 4, [87, 2, 84, 72, 45], ⟨45, true, (2989/12500)⟩⟩, ⟨.polynomial 5, [75, 63, 8, 65, 43], ⟨127, true, (3081/25000)⟩⟩, ⟨.polynomial 7, [87, 35, 79, 68, 54], ⟨489, true, (109723/1000000)⟩⟩, ⟨.polynomial 51, [71, 14, 11, 79, 13, 76, 51], ⟨36, true, (124517/1000000)⟩⟩, ⟨.polynomial 60, [30, 68, 73, 78, 29, 35, 31], ⟨267, true, (2503/25000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (2503/25000)⟩, ⟨36, true, (124517/1000000)⟩, ⟨489, true, (109723/1000000)⟩, ⟨127, true, (3081/25000)⟩, ⟨45, true, (2989/12500)⟩, ⟨148, true, (6647/40000)⟩, ⟨239, true, (2267/15625)⟩, ⟨145, true, (165319/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 16, [92, 69, 89, 11, 44, 17, 50], ⟨47, true, (202459/1000000)⟩⟩, ⟨.polynomial 53, [12, 67, 73, 8, 11, 68, 51], ⟨479, true, (106933/1000000)⟩⟩, ⟨.polynomial 18, [18, 69, 81, 90, 95, 19, 61], ⟨257, true, (111993/1000000)⟩⟩, ⟨.polynomial 19, [93, 44, 5, 28, 37, 67, 58], ⟨146, true, (77441/500000)⟩⟩, ⟨.polynomial 55, [37, 33, 49, 72, 14, 68, 36], ⟨689, true, (151409/1000000)⟩⟩, ⟨.polynomial 57, [6, 96, 81], ⟨34, true, (310517/1000000)⟩⟩, ⟨.polynomial 22, [5, 89, 4], ⟨49, true, (50299/125000)⟩⟩, ⟨.polynomial 61, [91, 62, 2], ⟨69, false, (316043/500000)⟩⟩]
def state37 : List Endpoint := [⟨69, false, (316043/500000)⟩, ⟨49, true, (50299/125000)⟩, ⟨34, true, (310517/1000000)⟩, ⟨689, true, (151409/1000000)⟩, ⟨146, true, (77441/500000)⟩, ⟨257, true, (111993/1000000)⟩, ⟨479, true, (106933/1000000)⟩, ⟨47, true, (202459/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [5, 11, 75], ⟨125, true, (328233/1000000)⟩⟩, ⟨.polynomial 58, [78, 7, 72], ⟨149, true, (292933/1000000)⟩⟩, ⟨.polynomial 32, [17], ⟨134, false, (334681/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 78, 97, 99, 101, 82, 16], ⟨478, true, (1619/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 76, 96, 37, 16, 19, 83], ⟨456, true, (140397/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 75, 96, 33, 95, 8], ⟨789, true, (62193/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 9, 27, 98, 108, 94, 20], ⟨236, true, (49263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 1, 98, 34, 109, 95, 21], ⟨237, true, (57231/500000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (57231/500000)⟩, ⟨236, true, (49263/500000)⟩, ⟨789, true, (62193/500000)⟩, ⟨456, true, (140397/1000000)⟩, ⟨478, true, (1619/12500)⟩, ⟨134, false, (334681/500000)⟩, ⟨149, true, (292933/1000000)⟩, ⟨125, true, (328233/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨237, true, (57231/500000)⟩, ⟨236, true, (49263/500000)⟩, ⟨456, true, (140397/1000000)⟩, ⟨478, true, (1619/12500)⟩, ⟨134, false, (334681/500000)⟩, ⟨149, true, (292933/1000000)⟩, ⟨125, true, (328233/1000000)⟩, ⟨49, true, (50299/125000)⟩, ⟨34, true, (310517/1000000)⟩, ⟨689, true, (151409/1000000)⟩, ⟨146, true, (77441/500000)⟩, ⟨257, true, (111993/1000000)⟩, ⟨479, true, (106933/1000000)⟩, ⟨267, true, (2503/25000)⟩, ⟨489, true, (109723/1000000)⟩, ⟨145, true, (165319/500000)⟩, ⟨378, true, (318247/1000000)⟩, ⟨349, true, (45291/125000)⟩, ⟨347, true, (314843/1000000)⟩, ⟨69, true, (83117/250000)⟩, ⟨18, true, (355031/1000000)⟩, ⟨24, true, (330327/1000000)⟩, ⟨457, true, (72319/500000)⟩, ⟨347, false, (528587/1000000)⟩, ⟨27, true, (14949/100000)⟩, ⟨467, true, (128843/1000000)⟩, ⟨126, true, (162637/1000000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 23, 25, 26, 27, 29, 30, 32, 33, 37, 40, 43, 44, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [41, 10, 26, 61, 39, 33], ⟨169, false, (25657/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [30, 26, 14, 62, 64, 59, 17], ⟨368, true, (122751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [25, 27, 59, 61, 77, 23, 26], ⟨26, true, (72347/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [39, 50, 1, 30, 21, 55, 6], ⟨467, true, (128847/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [40, 51, 2, 31, 21, 9, 18], ⟨469, true, (88181/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [40, 14, 61, 3, 36, 25, 73], ⟨16, true, (169131/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 56, 58, 28, 14, 79, 37], ⟨37, true, (64953/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [41, 57, 59, 29, 69, 13], ⟨127, true, (123263/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (123263/1000000)⟩, ⟨37, true, (64953/200000)⟩, ⟨16, true, (169131/1000000)⟩, ⟨469, true, (88181/500000)⟩, ⟨467, true, (128847/1000000)⟩, ⟨26, true, (72347/500000)⟩, ⟨368, true, (122751/1000000)⟩, ⟨169, false, (25657/50000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 58, 60, 30, 46, 12], ⟨347, false, (21141/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [42, 55, 21, 61, 81, 3, 28], ⟨67, true, (73261/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 56, 22, 62, 81, 30, 75], ⟨78, true, (180617/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 57, 23, 63, 62, 58, 20], ⟨678, true, (641/6250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 57, 58, 42, 27, 14, 65], ⟨457, true, (72329/500000)⟩⟩, ⟨.polynomial 35, [10, 85, 74], ⟨24, true, (165347/500000)⟩⟩, ⟨.polynomial 36, [7, 80, 69], ⟨39, true, (102153/200000)⟩⟩, ⟨.polynomial 37, [9, 82, 62], ⟨18, true, (355131/1000000)⟩⟩]
def state40 : List Endpoint := [⟨18, true, (355131/1000000)⟩, ⟨39, true, (102153/200000)⟩, ⟨24, true, (165347/500000)⟩, ⟨457, true, (72329/500000)⟩, ⟨678, true, (641/6250)⟩, ⟨78, true, (180617/500000)⟩, ⟨67, true, (73261/500000)⟩, ⟨347, false, (21141/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [6, 82, 61], ⟨69, true, (166261/500000)⟩⟩, ⟨.polynomial 40, [28, 9, 67], ⟨125, true, (5129/15625)⟩⟩, ⟨.polynomial 41, [77, 75, 14], ⟨347, true, (314847/1000000)⟩⟩, ⟨.polynomial 42, [78, 75, 14], ⟨349, true, (181181/500000)⟩⟩, ⟨.polynomial 43, [47, 18, 67], ⟨138, true, (164051/500000)⟩⟩, ⟨.polynomial 44, [78, 19, 9], ⟨378, true, (318311/1000000)⟩⟩, ⟨.polynomial 45, [20, 78, 31], ⟨389, true, (9179/25000)⟩⟩, ⟨.polynomial 46, [10, 75, 73], ⟨145, true, (165329/500000)⟩⟩]
def state41 : List Endpoint := [⟨145, true, (165329/500000)⟩, ⟨389, true, (9179/25000)⟩, ⟨378, true, (318311/1000000)⟩, ⟨138, true, (164051/500000)⟩, ⟨349, true, (181181/500000)⟩, ⟨347, true, (314847/1000000)⟩, ⟨125, true, (5129/15625)⟩, ⟨69, true, (166261/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [99, 3, 55, 87, 68], ⟨123, true, (100359/1000000)⟩⟩, ⟨.polynomial 50, [100, 2, 10, 88, 69], ⟨239, true, (18141/125000)⟩⟩, ⟨.polynomial 4, [99, 2, 96, 86, 63], ⟨45, true, (59783/250000)⟩⟩, ⟨.polynomial 5, [89, 77, 9, 79, 61], ⟨127, true, (123267/1000000)⟩⟩, ⟨.polynomial 51, [84, 14, 11, 92, 13, 89, 68], ⟨36, true, (31141/250000)⟩⟩, ⟨.polynomial 60, [30, 81, 86, 91, 29, 39, 33], ⟨267, true, (12521/125000)⟩⟩, ⟨.polynomial 16, [103, 82, 100, 11, 61, 17, 67], ⟨47, true, (202467/1000000)⟩⟩, ⟨.polynomial 53, [12, 80, 86, 7, 11, 81, 68], ⟨479, true, (106939/1000000)⟩⟩]
def state42 : List Endpoint := [⟨479, true, (106939/1000000)⟩, ⟨47, true, (202467/1000000)⟩, ⟨267, true, (12521/125000)⟩, ⟨36, true, (31141/250000)⟩, ⟨127, true, (123267/1000000)⟩, ⟨45, true, (59783/250000)⟩, ⟨239, true, (18141/125000)⟩, ⟨123, true, (100359/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨479, true, (106939/1000000)⟩, ⟨47, true, (202467/1000000)⟩, ⟨267, true, (12521/125000)⟩, ⟨36, true, (31141/250000)⟩, ⟨127, true, (123267/1000000)⟩, ⟨45, true, (59783/250000)⟩, ⟨239, true, (18141/125000)⟩, ⟨123, true, (100359/1000000)⟩, ⟨145, true, (165329/500000)⟩, ⟨378, true, (318311/1000000)⟩, ⟨349, true, (181181/500000)⟩, ⟨347, true, (314847/1000000)⟩, ⟨69, true, (166261/500000)⟩, ⟨18, true, (355131/1000000)⟩, ⟨457, true, (72329/500000)⟩, ⟨78, true, (180617/500000)⟩, ⟨67, true, (73261/500000)⟩, ⟨347, false, (21141/40000)⟩, ⟨16, true, (169131/1000000)⟩, ⟨467, true, (128847/1000000)⟩, ⟨368, true, (122751/1000000)⟩, ⟨169, false, (25657/50000)⟩, ⟨134, false, (334681/500000)⟩, ⟨149, true, (292933/1000000)⟩, ⟨49, true, (50299/125000)⟩, ⟨489, true, (109723/1000000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 19, 21, 22, 23, 26, 28, 30, 31, 36, 37, 39, 46, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [67, 27, 25, 18, 24, 44, 39], ⟨146, true, (154901/1000000)⟩⟩, ⟨.polynomial 55, [24, 21, 32, 49, 11, 45, 23], ⟨689, true, (75727/500000)⟩⟩, ⟨.polynomial 57, [5, 70, 58], ⟨34, true, (77641/250000)⟩⟩, ⟨.polynomial 22, [4, 65, 3], ⟨49, true, (201203/500000)⟩⟩, ⟨.polynomial 61, [67, 43, 2], ⟨69, false, (632041/1000000)⟩⟩, ⟨.polynomial 58, [54, 5, 48], ⟨149, true, (292939/1000000)⟩⟩, ⟨.polynomial 32, [14], ⟨134, false, (334671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [47, 51, 70, 25, 12, 15, 58], ⟨456, true, (140401/1000000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (140401/1000000)⟩, ⟨134, false, (334671/500000)⟩, ⟨149, true, (292939/1000000)⟩, ⟨69, false, (632041/1000000)⟩, ⟨49, true, (201203/500000)⟩, ⟨34, true, (77641/250000)⟩, ⟨689, true, (75727/500000)⟩, ⟨146, true, (154901/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [3, 50, 70, 24, 69, 6], ⟨789, true, (62201/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [48, 7, 21, 72, 80, 69, 15], ⟨236, true, (98531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [49, 1, 72, 25, 81, 70, 16], ⟨237, true, (114483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 30, 13, 69, 71, 66, 20], ⟨368, true, (122759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [29, 31, 66, 68, 19, 71, 16], ⟨126, true, (162711/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [48, 57, 1, 39, 23, 7, 38], ⟨469, true, (17637/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [48, 12, 67, 2, 44, 27, 78], ⟨16, true, (169157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 62, 64, 29, 12, 84, 45], ⟨37, true, (324773/1000000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (324773/1000000)⟩, ⟨16, true, (169157/1000000)⟩, ⟨469, true, (17637/100000)⟩, ⟨126, true, (162711/1000000)⟩, ⟨368, true, (122759/1000000)⟩, ⟨237, true, (114483/1000000)⟩, ⟨236, true, (98531/1000000)⟩, ⟨789, true, (62201/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 59, 16, 65, 84, 1, 28], ⟨67, true, (146537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [49, 60, 17, 66, 84, 30, 78], ⟨78, true, (361253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 61, 18, 67, 66, 62, 16], ⟨678, true, (102567/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [40, 61, 62, 48, 27, 11, 69], ⟨457, true, (144663/1000000)⟩⟩, ⟨.polynomial 36, [4, 82, 72], ⟨39, true, (510773/1000000)⟩⟩, ⟨.polynomial 37, [6, 84, 65], ⟨18, true, (355157/1000000)⟩⟩, ⟨.polynomial 38, [5, 84, 64], ⟨69, true, (332537/1000000)⟩⟩, ⟨.polynomial 42, [79, 76, 9], ⟨349, true, (36237/100000)⟩⟩]
def state45 : List Endpoint := [⟨349, true, (36237/100000)⟩, ⟨69, true, (332537/1000000)⟩, ⟨18, true, (355157/1000000)⟩, ⟨39, true, (510773/1000000)⟩, ⟨457, true, (144663/1000000)⟩, ⟨678, true, (102567/1000000)⟩, ⟨78, true, (361253/1000000)⟩, ⟨67, true, (146537/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [78, 12, 5], ⟨378, true, (159163/500000)⟩⟩, ⟨.polynomial 45, [13, 78, 23], ⟨389, true, (367213/1000000)⟩⟩, ⟨.polynomial 46, [6, 75, 73], ⟨145, true, (330663/1000000)⟩⟩, ⟨.polynomial 50, [98, 1, 6, 87, 68], ⟨239, true, (145139/1000000)⟩⟩, ⟨.polynomial 4, [97, 1, 94, 85, 64], ⟨45, true, (47827/200000)⟩⟩, ⟨.polynomial 60, [19, 78, 83, 88, 18, 28, 22], ⟨267, true, (100179/1000000)⟩⟩, ⟨.polynomial 16, [99, 79, 96, 41, 60, 10, 66], ⟨47, true, (50617/250000)⟩⟩, ⟨.polynomial 53, [42, 77, 83, 4, 7, 78, 67], ⟨479, true, (5347/50000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (5347/50000)⟩, ⟨47, true, (50617/250000)⟩, ⟨267, true, (100179/1000000)⟩, ⟨45, true, (47827/200000)⟩, ⟨239, true, (145139/1000000)⟩, ⟨145, true, (330663/1000000)⟩, ⟨389, true, (367213/1000000)⟩, ⟨378, true, (159163/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨479, true, (5347/50000)⟩, ⟨47, true, (50617/250000)⟩, ⟨267, true, (100179/1000000)⟩, ⟨45, true, (47827/200000)⟩, ⟨239, true, (145139/1000000)⟩, ⟨145, true, (330663/1000000)⟩, ⟨378, true, (159163/500000)⟩, ⟨349, true, (36237/100000)⟩, ⟨69, true, (332537/1000000)⟩, ⟨18, true, (355157/1000000)⟩, ⟨78, true, (361253/1000000)⟩, ⟨67, true, (146537/1000000)⟩, ⟨16, true, (169157/1000000)⟩, ⟨126, true, (162711/1000000)⟩, ⟨368, true, (122759/1000000)⟩, ⟨134, false, (334671/500000)⟩, ⟨149, true, (292939/1000000)⟩, ⟨49, true, (201203/500000)⟩, ⟨467, true, (128847/1000000)⟩, ⟨489, true, (109723/1000000)⟩, ⟨136, true, (112351/1000000)⟩, ⟨169, true, (285987/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 15, 17, 19, 20, 25, 26, 28, 51, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 19, [56, 21, 19, 12, 17, 35, 31], ⟨146, true, (77453/500000)⟩⟩, ⟨.polynomial 55, [17, 15, 26, 40, 8, 36, 16], ⟨689, true, (30293/200000)⟩⟩, ⟨.polynomial 22, [3, 54, 2], ⟨49, true, (50301/125000)⟩⟩, ⟨.polynomial 61, [56, 34, 1], ⟨69, false, (63203/100000)⟩⟩, ⟨.polynomial 58, [44, 4, 38], ⟨149, true, (14647/50000)⟩⟩, ⟨.polynomial 32, [10], ⟨134, false, (669337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [38, 41, 59, 18, 9, 11, 48], ⟨456, true, (70201/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [3, 40, 59, 18, 58, 5], ⟨789, true, (24881/200000)⟩⟩]
def state47 : List Endpoint := [⟨789, true, (24881/200000)⟩, ⟨456, true, (70201/500000)⟩, ⟨134, false, (669337/1000000)⟩, ⟨149, true, (14647/50000)⟩, ⟨69, false, (63203/100000)⟩, ⟨49, true, (50301/125000)⟩, ⟨689, true, (30293/200000)⟩, ⟨146, true, (77453/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [39, 6, 16, 61, 67, 58, 12], ⟨236, true, (24633/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [40, 1, 61, 19, 68, 59, 13], ⟨237, true, (114489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [40, 9, 23, 58, 39, 36], ⟨169, false, (513139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [33, 29, 13, 59, 61, 57, 17], ⟨368, true, (122761/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [40, 47, 0, 32, 19, 7, 31], ⟨469, true, (44093/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [40, 11, 57, 1, 37, 22, 67], ⟨16, true, (169163/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [40, 48, 14, 54, 71, 0, 22], ⟨67, true, (7327/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 49, 15, 55, 54, 50, 13], ⟨678, true, (102569/1000000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (102569/1000000)⟩, ⟨67, true, (7327/50000)⟩, ⟨16, true, (169163/1000000)⟩, ⟨469, true, (44093/250000)⟩, ⟨368, true, (122761/1000000)⟩, ⟨169, false, (513139/1000000)⟩, ⟨237, true, (114489/1000000)⟩, ⟨236, true, (24633/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 49, 50, 39, 21, 9, 57], ⟨457, true, (18083/125000)⟩⟩, ⟨.polynomial 37, [3, 70, 52], ⟨18, true, (355163/1000000)⟩⟩, ⟨.polynomial 38, [3, 70, 51], ⟨69, true, (16627/50000)⟩⟩, ⟨.polynomial 42, [66, 63, 6], ⟨349, true, (90593/250000)⟩⟩, ⟨.polynomial 44, [65, 8, 4], ⟨378, true, (31833/100000)⟩⟩, ⟨.polynomial 46, [4, 61, 59], ⟨145, true, (41333/125000)⟩⟩, ⟨.polynomial 60, [13, 62, 67, 71, 12, 21, 16], ⟨267, true, (100183/1000000)⟩⟩, ⟨.polynomial 19, [79, 44, 42, 9, 20, 58, 54], ⟨146, true, (154907/1000000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (154907/1000000)⟩, ⟨267, true, (100183/1000000)⟩, ⟨145, true, (41333/125000)⟩, ⟨378, true, (31833/100000)⟩, ⟨349, true, (90593/250000)⟩, ⟨69, true, (16627/50000)⟩, ⟨18, true, (355163/1000000)⟩, ⟨457, true, (18083/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨146, true, (154907/1000000)⟩, ⟨267, true, (100183/1000000)⟩, ⟨145, true, (41333/125000)⟩, ⟨378, true, (31833/100000)⟩, ⟨349, true, (90593/250000)⟩, ⟨69, true, (16627/50000)⟩, ⟨18, true, (355163/1000000)⟩, ⟨368, true, (122761/1000000)⟩, ⟨236, true, (24633/250000)⟩, ⟨134, false, (669337/1000000)⟩, ⟨149, true, (14647/50000)⟩, ⟨479, true, (5347/50000)⟩, ⟨467, true, (128847/1000000)⟩, ⟨247, false, (352049/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 12, 15, 18, 19, 24, 42, 46, 48, 49, 50, 51, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 55, [10, 7, 15, 24, 4, 20, 9], ⟨689, true, (151467/1000000)⟩⟩, ⟨.polynomial 32, [3], ⟨134, false, (83667/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [15, 14, 3, 31, 32, 30, 5], ⟨368, true, (61381/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [20, 2, 30, 0, 17, 9, 37], ⟨16, true, (33833/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [20, 23, 15, 29, 41, 0, 9], ⟨67, true, (146541/1000000)⟩⟩, ⟨.polynomial 37, [1, 38, 25], ⟨18, true, (71033/200000)⟩⟩, ⟨.polynomial 38, [1, 38, 24], ⟨69, true, (332541/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (332541/1000000)⟩, ⟨18, true, (71033/200000)⟩, ⟨67, true, (146541/1000000)⟩, ⟨16, true, (33833/200000)⟩, ⟨368, true, (61381/500000)⟩, ⟨134, false, (83667/125000)⟩, ⟨689, true, (151467/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-71033/200000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((83667/125000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-24633/250000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-33833/200000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-154907/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-332541/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (71033/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((71033/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨134, false, (83667/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((83667/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (24633/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((24633/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (33833/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((33833/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (154907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((154907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨69, true, (332541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((332541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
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
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((4989/40000),(93157/200000)), ((15489/125000),(138879/250000)), ((530641/1000000),(869419/1000000)), ((424609/1000000),(209231/250000)), ((530641/1000000),(869419/1000000)), ((47989/100000),(175051/200000)), ((178897/500000),(869419/1000000)), ((209083/1000000),(13379/20000)), ((33051/200000),(7073/12500)), ((67693/125000),(430211/500000)), ((198217/250000),1), ((4989/40000),(139633/250000)), ((15489/125000),(275391/500000)), ((409351/500000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(838641/1000000)), ((529671/1000000),(220/251)), ((47867/100000),(220/251)), ((112329/500000),(220/251)), ((65427/500000),(178271/250000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((79179/100000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(79179/100000)⟩, ⟨0,13,true,(163501/200000)⟩, ⟨1,5,true,(47867/100000)⟩, ⟨2,12,false,(558181/1000000)⟩, ⟨3,3,false,(838641/1000000)⟩, ⟨4,7,true,(65427/500000)⟩, ⟨5,6,true,(112329/500000)⟩, ⟨6,7,false,(178271/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(173991/200000)), ((23343/55000),(838641/1000000)), ((529671/1000000),(220/251)), ((47867/100000),(220/251)), ((347011/1000000),(220/251)), ((101929/500000),(27163/40000)), ((164309/1000000),(76587/125000)), ((21463/40000),(220/251)), ((79179/100000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(21463/40000)⟩, ⟨8,7,false,(700153/1000000)⟩, ⟨9,7,true,(101929/500000)⟩, ⟨10,8,true,(164309/1000000)⟩, ⟨11,6,true,(347011/1000000)⟩, ⟨12,8,false,(76587/125000)⟩, ⟨13,7,false,(27163/40000)⟩, ⟨14,2,false,(173991/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(466169/1000000)), ((24737/200000),(278213/500000)), ((529671/1000000),(173991/200000)), ((53063/125000),(838641/1000000)), ((529849/1000000),(173991/200000)), ((47867/100000),(875411/1000000)), ((347011/1000000),(220/251)), ((101929/500000),(27163/40000)), ((164309/1000000),(76587/125000)), ((21463/40000),(220/251)), ((79179/100000),1), ((31/251),(31657/55000)), ((24737/200000),(558181/1000000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨15,4,false,(173991/200000)⟩, ⟨16,5,false,(875411/1000000)⟩, ⟨17,12,true,(24737/200000)⟩, ⟨18,1,true,(24737/200000)⟩, ⟨19,1,false,(278213/500000)⟩, ⟨19,3,true,(53063/125000)⟩, ⟨20,0,false,(466169/1000000)⟩, ⟨20,4,true,(529849/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124619/1000000),(466169/1000000)), ((123869/1000000),(278213/500000)), ((529849/1000000),(173991/200000)), ((53063/125000),(838641/1000000)), ((529849/1000000),(173991/200000)), ((59973/125000),(875411/1000000)), ((347011/1000000),(220/251)), ((101929/500000),(27163/40000)), ((164309/1000000),(58011/100000)), ((21463/40000),(220/251)), ((792087/1000000),1), ((31/251),(559641/1000000)), ((24737/200000),(558181/1000000)), ((817997/1000000),1)]
def cutGroup3 : List Cut := [⟨21,8,false,(58011/100000)⟩, ⟨22,2,true,(529849/1000000)⟩, ⟨23,0,true,(124619/1000000)⟩, ⟨24,1,true,(123869/1000000)⟩, ⟨25,11,false,(559641/1000000)⟩, ⟨0,10,true,(792087/1000000)⟩, ⟨0,13,true,(817997/1000000)⟩, ⟨1,5,true,(59973/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124619/1000000),(466169/1000000)), ((123869/1000000),(278213/500000)), ((529849/1000000),(869747/1000000)), ((53063/125000),(209383/250000)), ((529849/1000000),(173991/200000)), ((59973/125000),(17507/20000)), ((347011/1000000),(108693/125000)), ((101929/500000),(27163/40000)), ((164309/1000000),(58011/100000)), ((21463/40000),(17507/20000)), ((792087/1000000),1), ((2493/20000),(559641/1000000)), ((123869/1000000),(551237/1000000)), ((817997/1000000),1)]
def cutGroup4 : List Cut := [⟨2,12,false,(551237/1000000)⟩, ⟨26,12,true,(123869/1000000)⟩, ⟨27,11,true,(2493/20000)⟩, ⟨28,2,false,(869747/1000000)⟩, ⟨3,3,false,(209383/250000)⟩, ⟨29,5,false,(17507/20000)⟩, ⟨30,6,false,(108693/125000)⟩, ⟨31,9,false,(17507/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24937/200000),(466169/1000000)), ((123869/1000000),(278213/500000)), ((529849/1000000),(869747/1000000)), ((53063/125000),(209383/250000)), ((529849/1000000),(869747/1000000)), ((59973/125000),(17507/20000)), ((357031/1000000),(108693/125000)), ((26083/125000),(669633/1000000)), ((82559/500000),(58011/100000)), ((108143/200000),(436913/500000)), ((792087/1000000),1), ((2493/20000),(559641/1000000)), ((123869/1000000),(551237/1000000)), ((817997/1000000),1)]
def cutGroup5 : List Cut := [⟨32,9,false,(436913/500000)⟩, ⟨7,9,true,(108143/200000)⟩, ⟨9,7,true,(26083/125000)⟩, ⟨10,8,true,(82559/500000)⟩, ⟨11,6,true,(357031/1000000)⟩, ⟨13,7,false,(669633/1000000)⟩, ⟨33,4,false,(869747/1000000)⟩, ⟨34,0,true,(24937/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24937/200000),(466169/1000000)), ((123901/1000000),(277919/500000)), ((529849/1000000),(434769/500000)), ((424609/1000000),(209383/250000)), ((529849/1000000),(434769/500000)), ((59973/125000),(10941/12500)), ((357031/1000000),(108693/125000)), ((26083/125000),(669633/1000000)), ((82559/500000),(58011/100000)), ((108143/200000),(436913/500000)), ((792087/1000000),1), ((24937/200000),(559641/1000000)), ((123901/1000000),(551237/1000000)), ((817997/1000000),1)]
def cutGroup6 : List Cut := [⟨35,11,true,(24937/200000)⟩, ⟨14,2,false,(434769/500000)⟩, ⟨15,4,false,(434769/500000)⟩, ⟨16,5,false,(10941/12500)⟩, ⟨17,12,true,(123901/1000000)⟩, ⟨18,1,true,(123901/1000000)⟩, ⟨19,1,false,(277919/500000)⟩, ⟨19,3,true,(424609/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4989/40000),(465863/1000000)), ((123901/1000000),(277919/500000)), ((132653/250000),(434769/500000)), ((424609/1000000),(209383/250000)), ((132653/250000),(434769/500000)), ((59973/125000),(10941/12500)), ((357031/1000000),(108693/125000)), ((26083/125000),(669633/1000000)), ((82559/500000),(567023/1000000)), ((108143/200000),(436913/500000)), ((198217/250000),1), ((24937/200000),(139633/250000)), ((123901/1000000),(551237/1000000)), ((409351/500000),1)]
def cutGroup7 : List Cut := [⟨20,0,false,(465863/1000000)⟩, ⟨20,4,true,(132653/250000)⟩, ⟨21,8,false,(567023/1000000)⟩, ⟨22,2,true,(132653/250000)⟩, ⟨23,0,true,(4989/40000)⟩, ⟨25,11,false,(139633/250000)⟩, ⟨0,10,true,(198217/250000)⟩, ⟨0,13,true,(409351/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((4989/40000),(465863/1000000)), ((123901/1000000),(277919/500000)), ((132653/250000),(434769/500000)), ((424609/1000000),(209231/250000)), ((132653/250000),(434769/500000)), ((47989/100000),(10941/12500)), ((357031/1000000),(869419/1000000)), ((209083/1000000),(669633/1000000)), ((82559/500000),(567023/1000000)), ((67693/125000),(430211/500000)), ((198217/250000),1), ((4989/40000),(139633/250000)), ((123901/1000000),(275391/500000)), ((409351/500000),1)]
def cutGroup8 : List Cut := [⟨1,5,true,(47989/100000)⟩, ⟨2,12,false,(275391/500000)⟩, ⟨27,11,true,(4989/40000)⟩, ⟨3,3,false,(209231/250000)⟩, ⟨30,6,false,(869419/1000000)⟩, ⟨32,9,false,(430211/500000)⟩, ⟨7,9,true,(67693/125000)⟩, ⟨9,7,true,(209083/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((4989/40000),(465863/1000000)), ((15489/125000),(277919/500000)), ((132653/250000),(869419/1000000)), ((424609/1000000),(209231/250000)), ((132653/250000),(869419/1000000)), ((47989/100000),(175051/200000)), ((178897/500000),(869419/1000000)), ((209083/1000000),(13379/20000)), ((33051/200000),(567023/1000000)), ((67693/125000),(430211/500000)), ((198217/250000),1), ((4989/40000),(139633/250000)), ((15489/125000),(275391/500000)), ((409351/500000),1)]
def cutGroup9 : List Cut := [⟨10,8,true,(33051/200000)⟩, ⟨11,6,true,(178897/500000)⟩, ⟨13,7,false,(13379/20000)⟩, ⟨14,2,false,(869419/1000000)⟩, ⟨15,4,false,(869419/1000000)⟩, ⟨16,5,false,(175051/200000)⟩, ⟨17,12,true,(15489/125000)⟩, ⟨18,1,true,(15489/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,1,false,(138879/250000)⟩, ⟨20,0,false,(93157/200000)⟩, ⟨20,4,true,(530641/1000000)⟩, ⟨21,8,false,(7073/12500)⟩, ⟨22,2,true,(530641/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  exact coordinate_bounds p hbox hs hstate50


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((7065814731/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-58587065847/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12862131803/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1896731083/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-130725063/1250000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((28454108641/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((40741534851/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1803721537/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((35199/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5792315481/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb17 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht10 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb20 = some (Bracket.fact (6,2,9) false))
  let tb21 := (Bracket.fact (6,2,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (165779439827/200000000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469359/1000000)⟩, ⟨135, false, (869419/1000000)⟩, ⟨349, false, (202440065399/250000000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨289, false, (109511/125000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨128, false, (104501152453/125000000000)⟩, ⟨125, false, (166052234053/200000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨247, false, (736250779249/1000000000000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (155983175117/250000000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨14, false, (75053/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨34, false, (788460298241/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (530641/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨125, true, (31909717981/100000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (58587065847/500000000000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨34, true, (70963936411/250000000000)⟩, ⟨29, true, (6340437639/62500000000)⟩, ⟨28, true, (988904613/10000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6985650981/40000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (165779439827/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((165779439827/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (275278889871/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((275278889871/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (568172351739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((568172351739/1000000000000))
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
    cap_seed hs (3,5,8) false (469359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((469359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (869419/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((869419/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (202440065399/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((202440065399/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (469359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((469359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (109511/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((109511/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (27662210037/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((27662210037/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (104501152453/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((104501152453/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (166052234053/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((166052234053/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (109511/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((109511/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (736250779249/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((736250779249/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108813166141/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108813166141/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (155983175117/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((155983175117/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (35011/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((35011/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (75053/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((75053/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (35011/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((35011/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65252504207/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65252504207/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26191117931/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26191117931/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (75053/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((75053/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (546421003993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((546421003993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (788460298241/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((788460298241/1000000000000))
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
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (530641/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-530641/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (431827648261/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-431827648261/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (130581/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-130581/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (31909717981/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-31909717981/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (112295130001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-112295130001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (58587065847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-58587065847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (530641/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-530641/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (70963936411/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-70963936411/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (6340437639/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-6340437639/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (988904613/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-988904613/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (6985650981/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-6985650981/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [[(1,[146, 189]), (-1,[148, 169]), (-1,[149, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(-1,[124, 369]), (-1,[146, 239]), (1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 73, 50], ⟨39, true, (151587/500000)⟩⟩, ⟨.polynomial 1, [21, 76, 31], ⟨69, false, (27571/40000)⟩⟩, ⟨.polynomial 2, [94, 83, 91, 87, 31], ⟨13, true, (873/8000)⟩⟩, ⟨.polynomial 3, [95, 52, 2, 71, 30], ⟨239, true, (19817/200000)⟩⟩, ⟨.polynomial 4, [64, 49, 61, 52, 14], ⟨148, true, (28169/200000)⟩⟩, ⟨.polynomial 5, [90, 53, 86, 66, 13], ⟨45, true, (53047/250000)⟩⟩, ⟨.polynomial 6, [91, 45, 86, 62, 29], ⟨357, true, (151257/1000000)⟩⟩, ⟨.polynomial 7, [74, 46, 71, 50, 10], ⟨127, true, (125753/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (125753/1000000)⟩, ⟨357, true, (151257/1000000)⟩, ⟨45, true, (53047/250000)⟩, ⟨148, true, (28169/200000)⟩, ⟨239, true, (19817/200000)⟩, ⟨13, true, (873/8000)⟩, ⟨69, false, (27571/40000)⟩, ⟨39, true, (151587/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 47, 64, 51, 11], ⟨137, true, (157539/1000000)⟩⟩, ⟨.polynomial 9, [4, 44, 51, 45, 9], ⟨146, true, (47277/500000)⟩⟩, ⟨.polynomial 10, [92, 47, 82, 55, 32], ⟨489, true, (103383/1000000)⟩⟩, ⟨.polynomial 11, [86, 44, 83, 47, 32], ⟨689, true, (60283/500000)⟩⟩, ⟨.polynomial 12, [91, 1, 84, 56, 36], ⟨589, true, (111423/1000000)⟩⟩, ⟨.polynomial 13, [86, 1, 85, 44, 11], ⟨789, true, (6869/62500)⟩⟩, ⟨.polynomial 14, [49, 85, 66, 81, 69, 80, 29], ⟨136, true, (21383/200000)⟩⟩, ⟨.polynomial 15, [103, 67, 87, 84, 102, 68, 26], ⟨36, true, (94937/1000000)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (94937/1000000)⟩, ⟨136, true, (21383/200000)⟩, ⟨789, true, (6869/62500)⟩, ⟨589, true, (111423/1000000)⟩, ⟨689, true, (60283/500000)⟩, ⟨489, true, (103383/1000000)⟩, ⟨146, true, (47277/500000)⟩, ⟨137, true, (157539/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 15, 91, 71, 93, 68, 20], ⟨16, true, (116071/1000000)⟩⟩, ⟨.polynomial 17, [84, 69, 7, 13, 83, 72, 26], ⟨126, true, (119/1250)⟩⟩, ⟨.polynomial 18, [5, 101, 90, 65, 97, 59, 40], ⟨469, true, (57611/500000)⟩⟩, ⟨.polynomial 19, [104, 62, 100, 77, 16, 65, 27], ⟨47, true, (78983/500000)⟩⟩, ⟨.polynomial 20, [102, 58, 9, 101, 92, 68, 21], ⟨49, true, (59939/200000)⟩⟩, ⟨.polynomial 21, [112, 60, 88, 101, 110, 67, 46], ⟨257, true, (50877/500000)⟩⟩, ⟨.polynomial 22, [104, 57, 11, 5, 1, 58, 42], ⟨146, true, (67243/500000)⟩⟩, ⟨.polynomial 23, [105, 57, 12, 101, 95, 66, 47], ⟨178, true, (59719/500000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (59719/500000)⟩, ⟨146, true, (67243/500000)⟩, ⟨257, true, (50877/500000)⟩, ⟨49, true, (59939/200000)⟩, ⟨47, true, (78983/500000)⟩, ⟨469, true, (57611/500000)⟩, ⟨126, true, (119/1250)⟩, ⟨16, true, (116071/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [55, 101, 97, 60, 98, 0, 24], ⟨67, true, (98433/1000000)⟩⟩, ⟨.polynomial 25, [5, 98, 65], ⟨49, true, (171983/500000)⟩⟩, ⟨.polynomial 26, [9, 101, 62], ⟨18, true, (302071/1000000)⟩⟩, ⟨.polynomial 27, [2, 100, 58], ⟨69, true, (284433/1000000)⟩⟩, ⟨.polynomial 28, [6, 20, 67], ⟨125, true, (320507/1000000)⟩⟩, ⟨.polynomial 29, [88, 81, 10], ⟨349, true, (150611/500000)⟩⟩, ⟨.polynomial 30, [21, 80, 64], ⟨139, true, (343539/1000000)⟩⟩, ⟨.polynomial 31, [7, 65, 17], ⟨189, true, (161171/500000)⟩⟩]
def state3 : List Endpoint := [⟨189, true, (161171/500000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨349, true, (150611/500000)⟩, ⟨125, true, (320507/1000000)⟩, ⟨69, true, (284433/1000000)⟩, ⟨18, true, (302071/1000000)⟩, ⟨49, true, (171983/500000)⟩, ⟨67, true, (98433/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨189, true, (161171/500000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨349, true, (150611/500000)⟩, ⟨125, true, (320507/1000000)⟩, ⟨69, true, (284433/1000000)⟩, ⟨18, true, (302071/1000000)⟩, ⟨49, true, (171983/500000)⟩, ⟨146, true, (67243/500000)⟩, ⟨257, true, (50877/500000)⟩, ⟨47, true, (78983/500000)⟩, ⟨126, true, (119/1250)⟩, ⟨16, true, (116071/1000000)⟩, ⟨36, true, (94937/1000000)⟩, ⟨136, true, (21383/200000)⟩, ⟨589, true, (111423/1000000)⟩, ⟨489, true, (103383/1000000)⟩, ⟨137, true, (157539/1000000)⟩, ⟨127, true, (125753/1000000)⟩, ⟨357, true, (151257/1000000)⟩, ⟨45, true, (53047/250000)⟩, ⟨148, true, (28169/200000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469359/1000000)⟩, ⟨135, false, (869419/1000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨128, false, (104501152453/125000000000)⟩, ⟨125, false, (166052234053/200000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨247, false, (736250779249/1000000000000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (155983175117/250000000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨14, false, (75053/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨34, false, (788460298241/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530641/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨34, true, (70963936411/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6985650981/40000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118, 121, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 33, [59], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [47, 68, 88, 14, 83, 18, 57], ⟨167, true, (25153/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [43, 54, 84, 86, 88, 60, 23], ⟨478, true, (15791/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [42, 53, 83, 15, 84, 41], ⟨69, false, (646837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [43, 54, 84, 16, 24, 63, 62], ⟨456, true, (2044/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [44, 55, 85, 17, 15, 61, 2], ⟨467, true, (26551/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [45, 56, 86, 18, 84, 7], ⟨689, true, (125937/1000000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (125937/1000000)⟩, ⟨467, true, (26551/250000)⟩, ⟨456, true, (2044/15625)⟩, ⟨69, false, (646837/1000000)⟩, ⟨478, true, (15791/125000)⟩, ⟨167, true, (25153/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [42, 15, 18, 80, 37, 29], ⟨169, false, (98769/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [42, 2, 79, 81, 83, 73, 69], ⟨368, true, (58247/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [41, 61, 27, 18, 46, 38, 8], ⟨347, false, (336007/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [41, 60, 80, 21, 82, 66, 7], ⟨467, true, (58743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 19, 25, 78, 104, 103, 101], ⟨26, true, (120581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [2, 1, 75, 79, 88, 86, 30], ⟨126, true, (18353/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [41, 65, 30, 32, 40, 39], ⟨378, false, (144053/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [40, 64, 5, 28, 80, 70, 11], ⟨467, true, (123233/1000000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (123233/1000000)⟩, ⟨378, false, (144053/250000)⟩, ⟨126, true, (18353/125000)⟩, ⟨26, true, (120581/1000000)⟩, ⟨467, true, (58743/500000)⟩, ⟨347, false, (336007/500000)⟩, ⟨368, true, (58247/500000)⟩, ⟨169, false, (98769/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [41, 65, 6, 29, 18, 70, 31], ⟨469, true, (79849/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [41, 65, 76, 33, 85, 75, 73], ⟨457, true, (61567/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [3, 65, 8, 80, 17, 99, 23], ⟨16, true, (39191/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 70, 74, 1, 110, 109, 108], ⟨27, true, (17101/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 71, 75, 2, 108, 107, 19], ⟨37, true, (40123/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [43, 72, 76, 3, 56, 55], ⟨247, false, (349237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [44, 73, 77, 4, 95, 25], ⟨127, true, (3937/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 74, 78, 5, 51, 21], ⟨347, false, (140449/250000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (140449/250000)⟩, ⟨127, true, (3937/31250)⟩, ⟨247, false, (349237/500000)⟩, ⟨37, true, (40123/125000)⟩, ⟨27, true, (17101/125000)⟩, ⟨16, true, (39191/250000)⟩, ⟨457, true, (61567/500000)⟩, ⟨469, true, (79849/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨347, false, (140449/250000)⟩, ⟨127, true, (3937/31250)⟩, ⟨247, false, (349237/500000)⟩, ⟨37, true, (40123/125000)⟩, ⟨27, true, (17101/125000)⟩, ⟨16, true, (39191/250000)⟩, ⟨469, true, (79849/500000)⟩, ⟨467, true, (123233/1000000)⟩, ⟨378, false, (144053/250000)⟩, ⟨126, true, (18353/125000)⟩, ⟨26, true, (120581/1000000)⟩, ⟨368, true, (58247/500000)⟩, ⟨169, false, (98769/200000)⟩, ⟨689, true, (125937/1000000)⟩, ⟨456, true, (2044/15625)⟩, ⟨69, false, (646837/1000000)⟩, ⟨167, true, (25153/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨69, true, (284433/1000000)⟩, ⟨18, true, (302071/1000000)⟩, ⟨49, true, (171983/500000)⟩, ⟨257, true, (50877/500000)⟩, ⟨136, true, (21383/200000)⟩, ⟨589, true, (111423/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨128, false, (104501152453/125000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨14, false, (75053/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530641/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 21, 22, 23, 25, 28, 29, 30, 32, 37, 38, 45, 46, 47, 49, 51, 52, 53, 54, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [26, 46, 50, 53, 80, 5, 20], ⟨67, true, (136107/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [27, 47, 51, 54, 80, 22, 72], ⟨78, true, (176499/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [28, 48, 52, 55, 53, 49, 15], ⟨678, true, (98563/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 48, 49, 19, 59, 17, 57], ⟨457, true, (33787/250000)⟩⟩, ⟨.polynomial 34, [87, 40], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 35, [84, 43], ⟨148, true, (165787/1000000)⟩⟩, ⟨.polynomial 36, [16, 86, 73], ⟨24, true, (306581/1000000)⟩⟩, ⟨.polynomial 0, [10, 79, 64], ⟨39, true, (63373/125000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (63373/125000)⟩, ⟨24, true, (306581/1000000)⟩, ⟨148, true, (165787/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (33787/250000)⟩, ⟨678, true, (98563/1000000)⟩, ⟨78, true, (176499/500000)⟩, ⟨67, true, (136107/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [13, 81, 55], ⟨18, true, (85691/250000)⟩⟩, ⟨.polynomial 38, [8, 81, 54], ⟨69, true, (322107/1000000)⟩⟩, ⟨.polynomial 39, [77, 76, 17], ⟨247, true, (309233/1000000)⟩⟩, ⟨.polynomial 40, [34, 12, 60], ⟨125, true, (160369/500000)⟩⟩, ⟨.polynomial 41, [74, 71, 19], ⟨347, true, (309233/1000000)⟩⟩, ⟨.polynomial 42, [75, 71, 19], ⟨349, true, (172849/500000)⟩⟩, ⟨.polynomial 43, [38, 25, 61], ⟨138, true, (316409/1000000)⟩⟩, ⟨.polynomial 44, [74, 26, 12], ⟨378, true, (308057/1000000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (308057/1000000)⟩, ⟨138, true, (316409/1000000)⟩, ⟨349, true, (172849/500000)⟩, ⟨347, true, (309233/1000000)⟩, ⟨125, true, (160369/500000)⟩, ⟨247, true, (309233/1000000)⟩, ⟨69, true, (322107/1000000)⟩, ⟨18, true, (85691/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [27, 74, 29], ⟨389, true, (335431/1000000)⟩⟩, ⟨.polynomial 46, [13, 70, 66], ⟨145, true, (80287/250000)⟩⟩, ⟨.polynomial 47, [34, 64, 63], ⟨169, true, (71653/250000)⟩⟩, ⟨.polynomial 48, [103, 4, 37, 88, 63], ⟨123, true, (101337/1000000)⟩⟩, ⟨.polynomial 49, [104, 4, 23, 89, 64], ⟨237, true, (107061/1000000)⟩⟩, ⟨.polynomial 3, [105, 4, 13, 90, 65], ⟨239, true, (143377/1000000)⟩⟩, ⟨.polynomial 5, [103, 4, 100, 86, 52], ⟨45, true, (237913/1000000)⟩⟩, ⟨.polynomial 50, [41, 5, 101, 86, 53], ⟨14, true, (7551/31250)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (7551/31250)⟩, ⟨45, true, (237913/1000000)⟩, ⟨239, true, (143377/1000000)⟩, ⟨237, true, (107061/1000000)⟩, ⟨123, true, (101337/1000000)⟩, ⟨169, true, (71653/250000)⟩, ⟨145, true, (80287/250000)⟩, ⟨389, true, (335431/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [92, 73, 12, 77, 51], ⟨127, true, (63011/500000)⟩⟩, ⟨.polynomial 10, [104, 50, 96, 80, 64], ⟨489, true, (21851/200000)⟩⟩, ⟨.polynomial 12, [102, 0, 97, 80, 67], ⟨589, true, (56689/500000)⟩⟩, ⟨.polynomial 51, [85, 20, 17, 97, 19, 94, 61], ⟨36, true, (24111/200000)⟩⟩, ⟨.polynomial 14, [9, 98, 86, 96, 47, 95, 62], ⟨136, true, (4583/40000)⟩⟩, ⟨.polynomial 52, [22, 88, 96, 32, 109, 8, 29], ⟨26, true, (12161/100000)⟩⟩, ⟨.polynomial 16, [77, 22, 103, 49, 21, 88, 58], ⟨16, true, (80417/500000)⟩⟩, ⟨.polynomial 19, [112, 84, 109, 18, 49, 27, 61], ⟨47, true, (39873/200000)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (39873/200000)⟩, ⟨16, true, (80417/500000)⟩, ⟨26, true, (12161/100000)⟩, ⟨136, true, (4583/40000)⟩, ⟨36, true, (24111/200000)⟩, ⟨589, true, (56689/500000)⟩, ⟨489, true, (21851/200000)⟩, ⟨127, true, (63011/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [19, 80, 89, 14, 18, 81, 62], ⟨479, true, (104409/1000000)⟩⟩, ⟨.polynomial 21, [26, 82, 101, 110, 115, 29, 75], ⟨257, true, (55197/500000)⟩⟩, ⟨.polynomial 22, [113, 15, 8, 3, 56, 81, 71], ⟨146, true, (73991/500000)⟩⟩, ⟨.polynomial 54, [99, 82, 17, 46, 95, 86, 52], ⟨568, true, (68589/500000)⟩⟩, ⟨.polynomial 55, [88, 47, 55, 87, 22, 83, 53], ⟨689, true, (133981/1000000)⟩⟩, ⟨.polynomial 56, [7, 117, 104], ⟨24, true, (30761/100000)⟩⟩, ⟨.polynomial 57, [10, 118, 100], ⟨34, true, (61311/200000)⟩⟩, ⟨.polynomial 25, [7, 111, 6], ⟨49, true, (198387/500000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (198387/500000)⟩, ⟨34, true, (61311/200000)⟩, ⟨24, true, (30761/100000)⟩, ⟨689, true, (133981/1000000)⟩, ⟨568, true, (68589/500000)⟩, ⟨146, true, (73991/500000)⟩, ⟨257, true, (55197/500000)⟩, ⟨479, true, (104409/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [9, 113, 87], ⟨18, true, (173417/500000)⟩⟩, ⟨.polynomial 28, [7, 16, 90], ⟨125, true, (41177/125000)⟩⟩, ⟨.polynomial 58, [95, 9, 88], ⟨149, true, (290409/1000000)⟩⟩, ⟨.polynomial 33, [25], ⟨134, false, (169713/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 93, 119, 121, 123, 99, 38], ⟨478, true, (129883/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [83, 92, 118, 14, 22, 27, 100], ⟨456, true, (69613/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [61, 91, 118, 45, 117, 9], ⟨789, true, (29761/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [84, 10, 37, 120, 131, 116, 25], ⟨236, true, (6147/62500)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (6147/62500)⟩, ⟨789, true, (29761/250000)⟩, ⟨456, true, (69613/500000)⟩, ⟨478, true, (129883/1000000)⟩, ⟨134, false, (169713/250000)⟩, ⟨149, true, (290409/1000000)⟩, ⟨125, true, (41177/125000)⟩, ⟨18, true, (173417/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (6147/62500)⟩, ⟨789, true, (29761/250000)⟩, ⟨456, true, (69613/500000)⟩, ⟨478, true, (129883/1000000)⟩, ⟨134, false, (169713/250000)⟩, ⟨149, true, (290409/1000000)⟩, ⟨125, true, (41177/125000)⟩, ⟨18, true, (173417/500000)⟩, ⟨49, true, (198387/500000)⟩, ⟨34, true, (61311/200000)⟩, ⟨24, true, (30761/100000)⟩, ⟨689, true, (133981/1000000)⟩, ⟨568, true, (68589/500000)⟩, ⟨146, true, (73991/500000)⟩, ⟨257, true, (55197/500000)⟩, ⟨479, true, (104409/1000000)⟩, ⟨136, true, (4583/40000)⟩, ⟨589, true, (56689/500000)⟩, ⟨489, true, (21851/200000)⟩, ⟨127, true, (63011/500000)⟩, ⟨14, true, (7551/31250)⟩, ⟨239, true, (143377/1000000)⟩, ⟨123, true, (101337/1000000)⟩, ⟨169, true, (71653/250000)⟩, ⟨145, true, (80287/250000)⟩, ⟨378, true, (308057/1000000)⟩, ⟨349, true, (172849/500000)⟩, ⟨347, true, (309233/1000000)⟩, ⟨247, true, (309233/1000000)⟩, ⟨69, true, (322107/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (33787/250000)⟩, ⟨678, true, (98563/1000000)⟩, ⟨78, true, (176499/500000)⟩, ⟨347, false, (140449/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨27, true, (17101/125000)⟩, ⟨467, true, (123233/1000000)⟩, ⟨378, false, (144053/250000)⟩, ⟨126, true, (18353/125000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨128, false, (104501152453/125000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨14, false, (75053/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 26, 28, 29, 30, 32, 34, 35, 37, 38, 43, 44, 45, 46, 48, 50, 52, 55, 56, 57, 64, 66, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 1, 85, 33, 96, 82, 21], ⟨237, true, (113317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [53, 14, 40, 81, 50, 44], ⟨169, false, (246843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 39, 81, 82, 84, 76, 27], ⟨368, true, (60817/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [53, 67, 81, 42, 31, 71, 6], ⟨467, true, (123531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [38, 0, 77, 79, 100, 14, 40], ⟨26, true, (67889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [39, 1, 78, 80, 27, 86, 24], ⟨126, true, (32601/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [52, 70, 3, 22, 33, 74, 9], ⟨467, true, (32067/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 71, 4, 23, 33, 12, 25], ⟨469, true, (173057/1000000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (173057/1000000)⟩, ⟨467, true, (32067/250000)⟩, ⟨126, true, (32601/200000)⟩, ⟨26, true, (67889/500000)⟩, ⟨467, true, (123531/1000000)⟩, ⟨368, true, (60817/500000)⟩, ⟨169, false, (246843/500000)⟩, ⟨237, true, (113317/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [46, 40, 5, 81, 49, 96, 15], ⟨16, true, (20723/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 75, 77, 40, 19, 39, 104], ⟨27, true, (4423/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 76, 78, 41, 19, 104, 51], ⟨37, true, (324699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 77, 79, 42, 92, 17], ⟨127, true, (63721/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 78, 80, 43, 60, 16], ⟨347, false, (266723/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [57, 79, 81, 44, 80, 25, 77], ⟨678, true, (100231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [57, 77, 29, 82, 107, 5, 43], ⟨67, true, (145503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [58, 78, 30, 83, 107, 22, 99], ⟨78, true, (72393/200000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (72393/200000)⟩, ⟨67, true, (145503/1000000)⟩, ⟨678, true, (100231/1000000)⟩, ⟨347, false, (266723/500000)⟩, ⟨127, true, (63721/500000)⟩, ⟨37, true, (324699/1000000)⟩, ⟨27, true, (4423/31250)⟩, ⟨16, true, (20723/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 78, 79, 56, 40, 18, 85], ⟨457, true, (72343/500000)⟩⟩, ⟨.polynomial 34, [27, 70], ⟨25, true, (96427/500000)⟩⟩, ⟨.polynomial 36, [13, 111, 98], ⟨24, true, (160889/500000)⟩⟩, ⟨.polynomial 0, [8, 104, 90], ⟨39, true, (510699/1000000)⟩⟩, ⟨.polynomial 37, [11, 106, 84], ⟨18, true, (43973/125000)⟩⟩, ⟨.polynomial 38, [6, 106, 83], ⟨69, true, (331503/1000000)⟩⟩, ⟨.polynomial 40, [36, 10, 88], ⟨125, true, (82709/250000)⟩⟩, ⟨.polynomial 41, [98, 96, 16], ⟨347, true, (78567/250000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (78567/250000)⟩, ⟨125, true, (82709/250000)⟩, ⟨69, true, (331503/1000000)⟩, ⟨18, true, (43973/125000)⟩, ⟨39, true, (510699/1000000)⟩, ⟨24, true, (160889/500000)⟩, ⟨25, true, (96427/500000)⟩, ⟨457, true, (72343/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨347, true, (78567/250000)⟩, ⟨125, true, (82709/250000)⟩, ⟨69, true, (331503/1000000)⟩, ⟨18, true, (43973/125000)⟩, ⟨39, true, (510699/1000000)⟩, ⟨24, true, (160889/500000)⟩, ⟨25, true, (96427/500000)⟩, ⟨457, true, (72343/500000)⟩, ⟨78, true, (72393/200000)⟩, ⟨67, true, (145503/1000000)⟩, ⟨678, true, (100231/1000000)⟩, ⟨347, false, (266723/500000)⟩, ⟨27, true, (4423/31250)⟩, ⟨16, true, (20723/125000)⟩, ⟨469, true, (173057/1000000)⟩, ⟨467, true, (32067/250000)⟩, ⟨126, true, (32601/200000)⟩, ⟨368, true, (60817/500000)⟩, ⟨237, true, (113317/1000000)⟩, ⟨236, true, (6147/62500)⟩, ⟨134, false, (169713/250000)⟩, ⟨149, true, (290409/1000000)⟩, ⟨49, true, (198387/500000)⟩, ⟨689, true, (133981/1000000)⟩, ⟨146, true, (73991/500000)⟩, ⟨136, true, (4583/40000)⟩, ⟨589, true, (56689/500000)⟩, ⟨14, true, (7551/31250)⟩, ⟨169, true, (71653/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨14, false, (75053/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 23, 24, 28, 29, 32, 35, 37, 40, 41, 44, 47, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [64, 61, 14], ⟨349, true, (359057/1000000)⟩⟩, ⟨.polynomial 43, [26, 18, 54], ⟨138, true, (329209/1000000)⟩⟩, ⟨.polynomial 44, [64, 19, 12], ⟨378, true, (62973/200000)⟩⟩, ⟨.polynomial 45, [20, 64, 26], ⟨389, true, (69723/200000)⟩⟩, ⟨.polynomial 46, [11, 61, 59], ⟨145, true, (165343/500000)⟩⟩, ⟨.polynomial 48, [88, 3, 36, 74, 55], ⟨123, true, (25879/250000)⟩⟩, ⟨.polynomial 3, [89, 2, 10, 75, 56], ⟨239, true, (146253/1000000)⟩⟩, ⟨.polynomial 59, [34, 66, 86, 2, 56], ⟨148, true, (166279/1000000)⟩⟩]
def state16 : List Endpoint := [⟨148, true, (166279/1000000)⟩, ⟨239, true, (146253/1000000)⟩, ⟨123, true, (25879/250000)⟩, ⟨145, true, (165343/500000)⟩, ⟨389, true, (69723/200000)⟩, ⟨378, true, (62973/200000)⟩, ⟨138, true, (329209/1000000)⟩, ⟨349, true, (359057/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [89, 3, 86, 74, 45], ⟨45, true, (121867/500000)⟩⟩, ⟨.polynomial 50, [40, 4, 87, 74, 46], ⟨14, true, (244693/1000000)⟩⟩, ⟨.polynomial 7, [78, 65, 11, 67, 44], ⟨127, true, (5107/40000)⟩⟩, ⟨.polynomial 10, [90, 37, 82, 70, 56], ⟨489, true, (109879/1000000)⟩⟩, ⟨.polynomial 12, [88, 0, 83, 70, 59], ⟨589, true, (56793/500000)⟩⟩, ⟨.polynomial 51, [74, 18, 15, 83, 17, 80, 53], ⟨36, true, (3089/25000)⟩⟩, ⟨.polynomial 60, [33, 71, 76, 82, 32, 38, 34], ⟨267, true, (99711/1000000)⟩⟩, ⟨.polynomial 19, [96, 72, 93, 15, 46, 22, 52], ⟨47, true, (204041/1000000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (204041/1000000)⟩, ⟨267, true, (99711/1000000)⟩, ⟨36, true, (3089/25000)⟩, ⟨589, true, (56793/500000)⟩, ⟨489, true, (109879/1000000)⟩, ⟨127, true, (5107/40000)⟩, ⟨14, true, (244693/1000000)⟩, ⟨45, true, (121867/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [16, 70, 76, 11, 15, 71, 53], ⟨479, true, (107397/1000000)⟩⟩, ⟨.polynomial 21, [22, 72, 85, 94, 99, 24, 65], ⟨257, true, (113459/1000000)⟩⟩, ⟨.polynomial 22, [97, 46, 6, 31, 40, 71, 61], ⟨146, true, (154329/1000000)⟩⟩, ⟨.polynomial 55, [40, 36, 51, 75, 18, 72, 39], ⟨689, true, (148287/1000000)⟩⟩, ⟨.polynomial 57, [6, 100, 84], ⟨34, true, (7739/25000)⟩⟩, ⟨.polynomial 25, [5, 93, 4], ⟨49, true, (202219/500000)⟩⟩, ⟨.polynomial 61, [95, 65, 2], ⟨69, false, (158497/250000)⟩⟩, ⟨.polynomial 28, [5, 12, 78], ⟨125, true, (167067/500000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (167067/500000)⟩, ⟨69, false, (158497/250000)⟩, ⟨49, true, (202219/500000)⟩, ⟨34, true, (7739/25000)⟩, ⟨689, true, (148287/1000000)⟩, ⟨146, true, (154329/1000000)⟩, ⟨257, true, (113459/1000000)⟩, ⟨479, true, (107397/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [81, 7, 76], ⟨149, true, (293397/1000000)⟩⟩, ⟨.polynomial 33, [20], ⟨134, false, (334657/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 81, 101, 103, 105, 85, 18], ⟨478, true, (129953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [71, 80, 100, 40, 18, 22, 86], ⟨456, true, (14113/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 79, 100, 37, 99, 8], ⟨789, true, (24711/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 9, 31, 102, 112, 98, 22], ⟨236, true, (49329/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 1, 102, 38, 113, 99, 23], ⟨237, true, (57511/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [72, 12, 47, 98, 70, 64], ⟨169, false, (123409/250000)⟩⟩]
def state19 : List Endpoint := [⟨169, false, (123409/250000)⟩, ⟨237, true, (57511/500000)⟩, ⟨236, true, (49329/500000)⟩, ⟨789, true, (24711/200000)⟩, ⟨456, true, (14113/100000)⟩, ⟨478, true, (129953/1000000)⟩, ⟨134, false, (334657/500000)⟩, ⟨149, true, (293397/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 47, 17, 99, 101, 95, 29], ⟨368, true, (6127/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [44, 48, 95, 97, 116, 38, 45], ⟨26, true, (70673/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [45, 49, 96, 98, 28, 102, 23], ⟨126, true, (16799/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [71, 88, 2, 60, 35, 92, 8], ⟨467, true, (128959/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [72, 89, 3, 61, 35, 11, 24], ⟨469, true, (35211/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [72, 17, 98, 4, 68, 40, 111], ⟨16, true, (41963/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [72, 93, 95, 45, 43, 44, 120], ⟨27, true, (146791/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 94, 96, 46, 18, 120, 70], ⟨37, true, (325191/1000000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (325191/1000000)⟩, ⟨27, true, (146791/1000000)⟩, ⟨16, true, (41963/250000)⟩, ⟨469, true, (35211/200000)⟩, ⟨467, true, (128959/1000000)⟩, ⟨126, true, (16799/100000)⟩, ⟨26, true, (70673/500000)⟩, ⟨368, true, (6127/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨37, true, (325191/1000000)⟩, ⟨27, true, (146791/1000000)⟩, ⟨16, true, (41963/250000)⟩, ⟨469, true, (35211/200000)⟩, ⟨467, true, (128959/1000000)⟩, ⟨126, true, (16799/100000)⟩, ⟨26, true, (70673/500000)⟩, ⟨368, true, (6127/50000)⟩, ⟨169, false, (123409/250000)⟩, ⟨237, true, (57511/500000)⟩, ⟨236, true, (49329/500000)⟩, ⟨456, true, (14113/100000)⟩, ⟨134, false, (334657/500000)⟩, ⟨149, true, (293397/1000000)⟩, ⟨125, true, (167067/500000)⟩, ⟨49, true, (202219/500000)⟩, ⟨689, true, (148287/1000000)⟩, ⟨146, true, (154329/1000000)⟩, ⟨257, true, (113459/1000000)⟩, ⟨479, true, (107397/1000000)⟩, ⟨589, true, (56793/500000)⟩, ⟨14, true, (244693/1000000)⟩, ⟨145, true, (165343/500000)⟩, ⟨69, true, (331503/1000000)⟩, ⟨18, true, (43973/125000)⟩, ⟨24, true, (160889/500000)⟩, ⟨457, true, (72343/500000)⟩, ⟨136, true, (4583/40000)⟩, ⟨169, true, (71653/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨14, false, (75053/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 23, 27, 30, 35, 42, 43, 45, 47, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [34, 55, 57, 26, 68, 14], ⟨127, true, (25643/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 56, 58, 27, 39, 13], ⟨347, false, (52703/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 54, 21, 59, 82, 4, 25], ⟨67, true, (147889/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [36, 55, 22, 60, 82, 27, 74], ⟨78, true, (363299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [37, 56, 23, 61, 60, 57, 20], ⟨678, true, (102339/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 56, 57, 35, 27, 16, 63], ⟨457, true, (146847/1000000)⟩⟩, ⟨.polynomial 34, [31, 48], ⟨25, true, (201737/1000000)⟩⟩, ⟨.polynomial 36, [13, 87, 74], ⟨24, true, (163673/500000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (163673/500000)⟩, ⟨25, true, (201737/1000000)⟩, ⟨457, true, (146847/1000000)⟩, ⟨678, true, (102339/1000000)⟩, ⟨78, true, (363299/1000000)⟩, ⟨67, true, (147889/1000000)⟩, ⟨347, false, (52703/100000)⟩, ⟨127, true, (25643/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 0, [8, 80, 68], ⟨39, true, (511191/1000000)⟩⟩, ⟨.polynomial 37, [11, 82, 62], ⟨18, true, (88463/250000)⟩⟩, ⟨.polynomial 38, [7, 82, 61], ⟨69, true, (333889/1000000)⟩⟩, ⟨.polynomial 40, [29, 10, 66], ⟨125, true, (167337/500000)⟩⟩, ⟨.polynomial 41, [76, 74, 16], ⟨347, true, (314959/1000000)⟩⟩, ⟨.polynomial 42, [77, 74, 16], ⟨349, true, (72411/200000)⟩⟩, ⟨.polynomial 43, [41, 21, 67], ⟨138, true, (66023/200000)⟩⟩, ⟨.polynomial 44, [77, 22, 10], ⟨378, true, (317879/1000000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (317879/1000000)⟩, ⟨138, true, (66023/200000)⟩, ⟨349, true, (72411/200000)⟩, ⟨347, true, (314959/1000000)⟩, ⟨125, true, (167337/500000)⟩, ⟨69, true, (333889/1000000)⟩, ⟨18, true, (88463/250000)⟩, ⟨39, true, (511191/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [23, 77, 32], ⟨389, true, (363827/1000000)⟩⟩, ⟨.polynomial 46, [11, 74, 72], ⟨145, true, (332847/1000000)⟩⟩, ⟨.polynomial 48, [101, 3, 49, 87, 68], ⟨123, true, (10367/100000)⟩⟩, ⟨.polynomial 3, [102, 2, 10, 88, 69], ⟨239, true, (74463/500000)⟩⟩, ⟨.polynomial 59, [41, 79, 99, 2, 69], ⟨148, true, (83783/500000)⟩⟩, ⟨.polynomial 5, [102, 3, 99, 87, 58], ⟨45, true, (245053/1000000)⟩⟩, ⟨.polynomial 50, [53, 4, 100, 87, 59], ⟨14, true, (245387/1000000)⟩⟩, ⟨.polynomial 7, [91, 78, 11, 80, 57], ⟨127, true, (128303/1000000)⟩⟩]
def state23 : List Endpoint := [⟨127, true, (128303/1000000)⟩, ⟨14, true, (245387/1000000)⟩, ⟨45, true, (245053/1000000)⟩, ⟨148, true, (83783/500000)⟩, ⟨239, true, (74463/500000)⟩, ⟨123, true, (10367/100000)⟩, ⟨145, true, (332847/1000000)⟩, ⟨389, true, (363827/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 10, [103, 44, 95, 83, 69], ⟨489, true, (21989/200000)⟩⟩, ⟨.polynomial 12, [101, 0, 96, 83, 72], ⟨589, true, (113607/1000000)⟩⟩, ⟨.polynomial 51, [87, 18, 15, 96, 17, 93, 66], ⟨36, true, (124457/1000000)⟩⟩, ⟨.polynomial 60, [37, 84, 89, 95, 36, 44, 39], ⟨267, true, (51321/500000)⟩⟩, ⟨.polynomial 19, [109, 85, 106, 15, 59, 22, 65], ⟨47, true, (51239/250000)⟩⟩, ⟨.polynomial 53, [16, 83, 89, 11, 15, 84, 66], ⟨479, true, (54011/500000)⟩⟩, ⟨.polynomial 21, [22, 85, 98, 107, 112, 24, 78], ⟨257, true, (114417/1000000)⟩⟩, ⟨.polynomial 22, [110, 59, 6, 33, 46, 84, 74], ⟨146, true, (19427/125000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (19427/125000)⟩, ⟨257, true, (114417/1000000)⟩, ⟨479, true, (54011/500000)⟩, ⟨47, true, (51239/250000)⟩, ⟨267, true, (51321/500000)⟩, ⟨36, true, (124457/1000000)⟩, ⟨589, true, (113607/1000000)⟩, ⟨489, true, (21989/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 55, [45, 39, 64, 88, 18, 85, 44], ⟨689, true, (151757/1000000)⟩⟩, ⟨.polynomial 57, [6, 113, 97], ⟨34, true, (310457/1000000)⟩⟩, ⟨.polynomial 25, [5, 106, 4], ⟨49, true, (202989/500000)⟩⟩, ⟨.polynomial 61, [108, 78, 2], ⟨69, false, (315259/500000)⟩⟩, ⟨.polynomial 28, [5, 12, 91], ⟨125, true, (8393/25000)⟩⟩, ⟨.polynomial 58, [94, 7, 89], ⟨149, true, (147011/500000)⟩⟩, ⟨.polynomial 33, [20], ⟨134, false, (667153/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 94, 114, 116, 118, 98, 18], ⟨478, true, (16267/125000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (16267/125000)⟩, ⟨134, false, (667153/1000000)⟩, ⟨149, true, (147011/500000)⟩, ⟨125, true, (8393/25000)⟩, ⟨69, false, (315259/500000)⟩, ⟨49, true, (202989/500000)⟩, ⟨34, true, (310457/1000000)⟩, ⟨689, true, (151757/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (16267/125000)⟩, ⟨134, false, (667153/1000000)⟩, ⟨149, true, (147011/500000)⟩, ⟨125, true, (8393/25000)⟩, ⟨69, false, (315259/500000)⟩, ⟨49, true, (202989/500000)⟩, ⟨34, true, (310457/1000000)⟩, ⟨689, true, (151757/1000000)⟩, ⟨146, true, (19427/125000)⟩, ⟨257, true, (114417/1000000)⟩, ⟨479, true, (54011/500000)⟩, ⟨267, true, (51321/500000)⟩, ⟨589, true, (113607/1000000)⟩, ⟨489, true, (21989/200000)⟩, ⟨127, true, (128303/1000000)⟩, ⟨14, true, (245387/1000000)⟩, ⟨45, true, (245053/1000000)⟩, ⟨239, true, (74463/500000)⟩, ⟨123, true, (10367/100000)⟩, ⟨145, true, (332847/1000000)⟩, ⟨378, true, (317879/1000000)⟩, ⟨349, true, (72411/200000)⟩, ⟨347, true, (314959/1000000)⟩, ⟨69, true, (333889/1000000)⟩, ⟨18, true, (88463/250000)⟩, ⟨24, true, (163673/500000)⟩, ⟨25, true, (201737/1000000)⟩, ⟨457, true, (146847/1000000)⟩, ⟨78, true, (363299/1000000)⟩, ⟨67, true, (147889/1000000)⟩, ⟨347, false, (52703/100000)⟩, ⟨27, true, (146791/1000000)⟩, ⟨16, true, (41963/250000)⟩, ⟨467, true, (128959/1000000)⟩, ⟨126, true, (16799/100000)⟩, ⟨136, true, (4583/40000)⟩, ⟨169, true, (71653/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨345, false, (469359/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 29, 30, 32, 33, 34, 36, 37, 38, 41, 42, 44, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [51, 59, 79, 32, 16, 19, 65], ⟨456, true, (141561/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 58, 79, 30, 78, 8], ⟨789, true, (124747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 9, 25, 81, 91, 77, 19], ⟨236, true, (49471/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 1, 81, 31, 92, 78, 20], ⟨237, true, (116213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [53, 12, 38, 77, 51, 45], ⟨169, false, (493621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [42, 38, 16, 78, 80, 74, 25], ⟨368, true, (61471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [36, 39, 74, 76, 95, 31, 37], ⟨26, true, (35961/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [37, 40, 75, 77, 25, 81, 21], ⟨126, true, (33797/200000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (33797/200000)⟩, ⟨26, true, (35961/250000)⟩, ⟨368, true, (61471/500000)⟩, ⟨169, false, (493621/1000000)⟩, ⟨237, true, (116213/1000000)⟩, ⟨236, true, (49471/500000)⟩, ⟨789, true, (124747/1000000)⟩, ⟨456, true, (141561/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [52, 67, 2, 43, 30, 71, 8], ⟨467, true, (64541/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 68, 3, 44, 30, 11, 22], ⟨469, true, (176723/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [53, 17, 77, 4, 49, 34, 90], ⟨16, true, (84533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 72, 74, 38, 36, 37, 99], ⟨27, true, (37289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 73, 75, 39, 18, 99, 51], ⟨37, true, (162669/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 74, 76, 40, 87, 16], ⟨127, true, (64237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 75, 77, 41, 60, 15], ⟨347, false, (525577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [56, 73, 25, 78, 101, 4, 38], ⟨67, true, (29723/200000)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (29723/200000)⟩, ⟨347, false, (525577/1000000)⟩, ⟨127, true, (64237/500000)⟩, ⟨37, true, (162669/500000)⟩, ⟨27, true, (37289/250000)⟩, ⟨16, true, (84533/500000)⟩, ⟨469, true, (176723/1000000)⟩, ⟨467, true, (64541/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 74, 26, 79, 101, 40, 93], ⟨78, true, (363787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 75, 27, 80, 79, 76, 24], ⟨678, true, (4117/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 75, 76, 56, 37, 17, 82], ⟨457, true, (147337/1000000)⟩⟩, ⟨.polynomial 36, [12, 105, 92], ⟨24, true, (82461/250000)⟩⟩, ⟨.polynomial 0, [7, 98, 86], ⟨39, true, (255669/500000)⟩⟩, ⟨.polynomial 37, [10, 100, 80], ⟨18, true, (177533/500000)⟩⟩, ⟨.polynomial 38, [6, 100, 79], ⟨69, true, (66923/200000)⟩⟩, ⟨.polynomial 40, [32, 9, 84], ⟨125, true, (335891/1000000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (335891/1000000)⟩, ⟨69, true, (66923/200000)⟩, ⟨18, true, (177533/500000)⟩, ⟨39, true, (255669/500000)⟩, ⟨24, true, (82461/250000)⟩, ⟨457, true, (147337/1000000)⟩, ⟨678, true, (4117/40000)⟩, ⟨78, true, (363787/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨125, true, (335891/1000000)⟩, ⟨69, true, (66923/200000)⟩, ⟨18, true, (177533/500000)⟩, ⟨39, true, (255669/500000)⟩, ⟨24, true, (82461/250000)⟩, ⟨457, true, (147337/1000000)⟩, ⟨678, true, (4117/40000)⟩, ⟨78, true, (363787/1000000)⟩, ⟨67, true, (29723/200000)⟩, ⟨347, false, (525577/1000000)⟩, ⟨27, true, (37289/250000)⟩, ⟨16, true, (84533/500000)⟩, ⟨469, true, (176723/1000000)⟩, ⟨467, true, (64541/500000)⟩, ⟨126, true, (33797/200000)⟩, ⟨368, true, (61471/500000)⟩, ⟨237, true, (116213/1000000)⟩, ⟨236, true, (49471/500000)⟩, ⟨134, false, (667153/1000000)⟩, ⟨149, true, (147011/500000)⟩, ⟨49, true, (202989/500000)⟩, ⟨689, true, (151757/1000000)⟩, ⟨146, true, (19427/125000)⟩, ⟨589, true, (113607/1000000)⟩, ⟨14, true, (245387/1000000)⟩, ⟨136, true, (4583/40000)⟩, ⟨169, true, (71653/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨49, false, (26191117931/31250000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 20, 21, 25, 26, 29, 31, 32, 36, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [59, 57, 13], ⟨347, true, (157541/500000)⟩⟩, ⟨.polynomial 42, [60, 57, 13], ⟨349, true, (362723/1000000)⟩⟩, ⟨.polynomial 43, [27, 17, 50], ⟨138, true, (330517/1000000)⟩⟩, ⟨.polynomial 44, [60, 18, 9], ⟨378, true, (318867/1000000)⟩⟩, ⟨.polynomial 45, [19, 60, 25], ⟨389, true, (367699/1000000)⟩⟩, ⟨.polynomial 46, [10, 57, 55], ⟨145, true, (333337/1000000)⟩⟩, ⟨.polynomial 48, [84, 3, 35, 70, 51], ⟨123, true, (51869/500000)⟩⟩, ⟨.polynomial 3, [85, 2, 10, 71, 52], ⟨239, true, (14961/100000)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (14961/100000)⟩, ⟨123, true, (51869/500000)⟩, ⟨145, true, (333337/1000000)⟩, ⟨389, true, (367699/1000000)⟩, ⟨378, true, (318867/1000000)⟩, ⟨138, true, (330517/1000000)⟩, ⟨349, true, (362723/1000000)⟩, ⟨347, true, (157541/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [32, 62, 82, 2, 52], ⟨148, true, (167857/1000000)⟩⟩, ⟨.polynomial 5, [85, 3, 82, 70, 44], ⟨45, true, (30669/125000)⟩⟩, ⟨.polynomial 50, [39, 4, 83, 70, 45], ⟨14, true, (30693/125000)⟩⟩, ⟨.polynomial 7, [74, 61, 11, 63, 43], ⟨127, true, (64251/500000)⟩⟩, ⟨.polynomial 10, [86, 35, 78, 66, 53], ⟨489, true, (1718/15625)⟩⟩, ⟨.polynomial 12, [84, 0, 79, 66, 56], ⟨589, true, (11361/100000)⟩⟩, ⟨.polynomial 51, [70, 18, 15, 79, 17, 76, 51], ⟨36, true, (24963/200000)⟩⟩, ⟨.polynomial 60, [32, 67, 72, 78, 31, 37, 33], ⟨267, true, (103479/1000000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (103479/1000000)⟩, ⟨36, true, (24963/200000)⟩, ⟨589, true, (11361/100000)⟩, ⟨489, true, (1718/15625)⟩, ⟨127, true, (64251/500000)⟩, ⟨14, true, (30693/125000)⟩, ⟨45, true, (30669/125000)⟩, ⟨148, true, (167857/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [92, 68, 89, 15, 45, 21, 51], ⟨47, true, (205153/1000000)⟩⟩, ⟨.polynomial 53, [16, 66, 72, 11, 15, 67, 52], ⟨479, true, (108159/1000000)⟩⟩, ⟨.polynomial 22, [92, 44, 5, 29, 38, 66, 57], ⟨146, true, (155733/1000000)⟩⟩, ⟨.polynomial 55, [38, 34, 49, 70, 17, 67, 37], ⟨689, true, (152633/1000000)⟩⟩, ⟨.polynomial 57, [5, 95, 79], ⟨34, true, (62163/200000)⟩⟩, ⟨.polynomial 25, [4, 88, 3], ⟨49, true, (50789/125000)⟩⟩, ⟨.polynomial 61, [90, 61, 2], ⟨69, false, (314821/500000)⟩⟩, ⟨.polynomial 58, [75, 5, 70], ⟨149, true, (294159/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (294159/1000000)⟩, ⟨69, false, (314821/500000)⟩, ⟨49, true, (50789/125000)⟩, ⟨34, true, (62163/200000)⟩, ⟨689, true, (152633/1000000)⟩, ⟨146, true, (155733/1000000)⟩, ⟨479, true, (108159/1000000)⟩, ⟨47, true, (205153/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [18], ⟨134, false, (666663/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 75, 95, 97, 99, 79, 16], ⟨478, true, (65089/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [66, 74, 94, 37, 16, 20, 80], ⟨456, true, (141659/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 73, 94, 35, 93, 7], ⟨789, true, (2501/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 8, 29, 96, 106, 92, 20], ⟨236, true, (49507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [68, 1, 96, 36, 107, 93, 21], ⟨237, true, (7283/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [68, 11, 44, 92, 66, 61], ⟨169, false, (246809/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [58, 44, 15, 93, 95, 89, 27], ⟨368, true, (123073/1000000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (123073/1000000)⟩, ⟨169, false, (246809/500000)⟩, ⟨237, true, (7283/62500)⟩, ⟨236, true, (49507/500000)⟩, ⟨789, true, (2501/20000)⟩, ⟨456, true, (141659/1000000)⟩, ⟨478, true, (65089/500000)⟩, ⟨134, false, (666663/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [41, 45, 89, 91, 110, 36, 42], ⟨26, true, (28969/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [42, 46, 90, 92, 26, 96, 21], ⟨126, true, (33849/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [68, 82, 2, 59, 33, 86, 8], ⟨467, true, (64553/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [69, 83, 3, 60, 33, 11, 22], ⟨469, true, (176877/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [69, 16, 92, 4, 65, 38, 105], ⟨16, true, (84733/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 87, 89, 42, 16, 113, 66], ⟨37, true, (81349/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 85, 20, 90, 113, 1, 39], ⟨67, true, (29767/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 86, 21, 91, 113, 41, 105], ⟨78, true, (72809/200000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (72809/200000)⟩, ⟨67, true, (29767/200000)⟩, ⟨37, true, (81349/250000)⟩, ⟨16, true, (84733/500000)⟩, ⟨469, true, (176877/1000000)⟩, ⟨467, true, (64553/500000)⟩, ⟨126, true, (33849/200000)⟩, ⟨26, true, (28969/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨78, true, (72809/200000)⟩, ⟨67, true, (29767/200000)⟩, ⟨37, true, (81349/250000)⟩, ⟨16, true, (84733/500000)⟩, ⟨469, true, (176877/1000000)⟩, ⟨467, true, (64553/500000)⟩, ⟨126, true, (33849/200000)⟩, ⟨26, true, (28969/200000)⟩, ⟨368, true, (123073/1000000)⟩, ⟨169, false, (246809/500000)⟩, ⟨237, true, (7283/62500)⟩, ⟨236, true, (49507/500000)⟩, ⟨456, true, (141659/1000000)⟩, ⟨134, false, (666663/1000000)⟩, ⟨149, true, (294159/1000000)⟩, ⟨49, true, (50789/125000)⟩, ⟨689, true, (152633/1000000)⟩, ⟨146, true, (155733/1000000)⟩, ⟨479, true, (108159/1000000)⟩, ⟨589, true, (11361/100000)⟩, ⟨14, true, (30693/125000)⟩, ⟨145, true, (333337/1000000)⟩, ⟨136, true, (4583/40000)⟩, ⟨169, true, (71653/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨249, false, (109511/125000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨58, false, (35011/40000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (431827648261/1000000000000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 21, 22, 26, 29, 34, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [28, 43, 18, 48, 47, 44, 16], ⟨678, true, (103073/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 43, 44, 26, 22, 13, 50], ⟨457, true, (18431/125000)⟩⟩, ⟨.polynomial 36, [9, 73, 60], ⟨24, true, (66169/200000)⟩⟩, ⟨.polynomial 0, [5, 66, 54], ⟨39, true, (127849/250000)⟩⟩, ⟨.polynomial 37, [7, 68, 48], ⟨18, true, (177733/500000)⟩⟩, ⟨.polynomial 38, [6, 68, 47], ⟨69, true, (66967/200000)⟩⟩, ⟨.polynomial 41, [61, 59, 11], ⟨347, true, (157553/500000)⟩⟩, ⟨.polynomial 42, [62, 59, 11], ⟨349, true, (362877/1000000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (362877/1000000)⟩, ⟨347, true, (157553/500000)⟩, ⟨69, true, (66967/200000)⟩, ⟨18, true, (177733/500000)⟩, ⟨39, true, (127849/250000)⟩, ⟨24, true, (66169/200000)⟩, ⟨457, true, (18431/125000)⟩, ⟨678, true, (103073/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [61, 16, 7], ⟨378, true, (159573/500000)⟩⟩, ⟨.polynomial 45, [17, 61, 25], ⟨389, true, (184353/500000)⟩⟩, ⟨.polynomial 46, [8, 58, 56], ⟨145, true, (41681/125000)⟩⟩, ⟨.polynomial 3, [85, 1, 7, 71, 52], ⟨239, true, (149791/1000000)⟩⟩, ⟨.polynomial 59, [32, 62, 82, 1, 52], ⟨148, true, (41981/250000)⟩⟩, ⟨.polynomial 5, [85, 2, 82, 70, 45], ⟨45, true, (12271/50000)⟩⟩, ⟨.polynomial 50, [40, 3, 83, 70, 46], ⟨14, true, (245579/1000000)⟩⟩, ⟨.polynomial 10, [85, 34, 77, 65, 53], ⟨489, true, (109953/1000000)⟩⟩]
def state35 : List Endpoint := [⟨489, true, (109953/1000000)⟩, ⟨14, true, (245579/1000000)⟩, ⟨45, true, (12271/50000)⟩, ⟨148, true, (41981/250000)⟩, ⟨239, true, (149791/1000000)⟩, ⟨145, true, (41681/125000)⟩, ⟨389, true, (184353/500000)⟩, ⟨378, true, (159573/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [68, 13, 10, 77, 12, 74, 50], ⟨36, true, (2499/20000)⟩⟩, ⟨.polynomial 60, [28, 65, 70, 76, 27, 34, 30], ⟨267, true, (51847/500000)⟩⟩, ⟨.polynomial 19, [90, 66, 87, 11, 44, 16, 50], ⟨47, true, (205197/1000000)⟩⟩, ⟨.polynomial 53, [12, 64, 70, 8, 11, 65, 51], ⟨479, true, (10819/100000)⟩⟩, ⟨.polynomial 22, [90, 43, 4, 23, 35, 64, 56], ⟨146, true, (155819/1000000)⟩⟩, ⟨.polynomial 55, [35, 29, 48, 68, 13, 65, 34], ⟨689, true, (3057/20000)⟩⟩, ⟨.polynomial 57, [5, 93, 77], ⟨34, true, (6219/20000)⟩⟩, ⟨.polynomial 25, [4, 86, 3], ⟨49, true, (406387/1000000)⟩⟩]
def state36 : List Endpoint := [⟨49, true, (406387/1000000)⟩, ⟨34, true, (6219/20000)⟩, ⟨689, true, (3057/20000)⟩, ⟨146, true, (155819/1000000)⟩, ⟨479, true, (10819/100000)⟩, ⟨47, true, (205197/1000000)⟩, ⟨267, true, (51847/500000)⟩, ⟨36, true, (2499/20000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [88, 60, 2], ⟨69, false, (25177/40000)⟩⟩, ⟨.polynomial 58, [73, 5, 68], ⟨149, true, (29419/100000)⟩⟩, ⟨.polynomial 33, [15], ⟨134, false, (83319/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 73, 93, 95, 97, 77, 14], ⟨478, true, (130187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 72, 92, 31, 14, 17, 78], ⟨456, true, (141681/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 71, 92, 30, 91, 7], ⟨789, true, (1001/8000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 8, 24, 94, 104, 90, 18], ⟨236, true, (49517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [67, 1, 94, 31, 105, 91, 19], ⟨237, true, (5831/50000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (5831/50000)⟩, ⟨236, true, (49517/500000)⟩, ⟨789, true, (1001/8000)⟩, ⟨456, true, (141681/1000000)⟩, ⟨478, true, (130187/1000000)⟩, ⟨134, false, (83319/125000)⟩, ⟨149, true, (29419/100000)⟩, ⟨69, false, (25177/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨237, true, (5831/50000)⟩, ⟨236, true, (49517/500000)⟩, ⟨456, true, (141681/1000000)⟩, ⟨478, true, (130187/1000000)⟩, ⟨134, false, (83319/125000)⟩, ⟨149, true, (29419/100000)⟩, ⟨49, true, (406387/1000000)⟩, ⟨34, true, (6219/20000)⟩, ⟨689, true, (3057/20000)⟩, ⟨146, true, (155819/1000000)⟩, ⟨479, true, (10819/100000)⟩, ⟨267, true, (51847/500000)⟩, ⟨489, true, (109953/1000000)⟩, ⟨14, true, (245579/1000000)⟩, ⟨145, true, (41681/125000)⟩, ⟨378, true, (159573/500000)⟩, ⟨349, true, (362877/1000000)⟩, ⟨347, true, (157553/500000)⟩, ⟨69, true, (66967/200000)⟩, ⟨18, true, (177733/500000)⟩, ⟨457, true, (18431/125000)⟩, ⟨467, true, (64553/500000)⟩, ⟨126, true, (33849/200000)⟩, ⟨136, true, (4583/40000)⟩, ⟨169, true, (71653/250000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨145, false, (568172351739/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨129, false, (27662210037/50000000000)⟩, ⟨124, false, (108813166141/125000000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (546421003993/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 21, 23, 24, 25, 26, 27, 30, 37, 38, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [35, 9, 22, 56, 34, 29], ⟨169, false, (493617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [26, 22, 12, 57, 59, 54, 16], ⟨368, true, (12311/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [34, 45, 0, 25, 19, 49, 5], ⟨467, true, (12911/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [35, 46, 1, 26, 19, 8, 15], ⟨469, true, (88457/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [35, 12, 55, 2, 31, 23, 66], ⟨16, true, (84789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 50, 52, 25, 12, 74, 32], ⟨37, true, (162709/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 48, 16, 53, 74, 1, 24], ⟨67, true, (74449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [36, 49, 17, 54, 74, 26, 66], ⟨78, true, (364127/1000000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (364127/1000000)⟩, ⟨67, true, (74449/500000)⟩, ⟨37, true, (162709/500000)⟩, ⟨16, true, (84789/500000)⟩, ⟨469, true, (88457/500000)⟩, ⟨467, true, (12911/100000)⟩, ⟨368, true, (12311/100000)⟩, ⟨169, false, (493617/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [37, 50, 18, 55, 54, 51, 16], ⟨678, true, (103109/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 50, 51, 35, 23, 11, 57], ⟨457, true, (147473/1000000)⟩⟩, ⟨.polynomial 0, [4, 70, 60], ⟨39, true, (255709/500000)⟩⟩, ⟨.polynomial 37, [6, 72, 54], ⟨18, true, (177789/500000)⟩⟩, ⟨.polynomial 38, [5, 72, 53], ⟨69, true, (167449/500000)⟩⟩, ⟨.polynomial 41, [67, 65, 10], ⟨347, true, (31511/100000)⟩⟩, ⟨.polynomial 42, [68, 65, 10], ⟨349, true, (181457/500000)⟩⟩, ⟨.polynomial 44, [67, 13, 6], ⟨378, true, (319219/1000000)⟩⟩]
def state39 : List Endpoint := [⟨378, true, (319219/1000000)⟩, ⟨349, true, (181457/500000)⟩, ⟨347, true, (31511/100000)⟩, ⟨69, true, (167449/500000)⟩, ⟨18, true, (177789/500000)⟩, ⟨39, true, (255709/500000)⟩, ⟨457, true, (147473/1000000)⟩, ⟨678, true, (103109/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [14, 67, 24], ⟨389, true, (1153/3125)⟩⟩, ⟨.polynomial 46, [7, 64, 62], ⟨145, true, (333473/1000000)⟩⟩, ⟨.polynomial 3, [89, 1, 7, 76, 58], ⟨239, true, (74919/500000)⟩⟩, ⟨.polynomial 59, [32, 68, 86, 1, 58], ⟨148, true, (83969/500000)⟩⟩, ⟨.polynomial 5, [89, 2, 86, 75, 53], ⟨45, true, (49087/200000)⟩⟩, ⟨.polynomial 60, [22, 68, 73, 78, 21, 30, 25], ⟨267, true, (103751/1000000)⟩⟩, ⟨.polynomial 53, [8, 66, 72, 4, 7, 67, 55], ⟨479, true, (108197/1000000)⟩⟩, ⟨.polynomial 22, [90, 47, 35, 18, 29, 66, 59], ⟨146, true, (155841/1000000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (155841/1000000)⟩, ⟨479, true, (108197/1000000)⟩, ⟨267, true, (103751/1000000)⟩, ⟨45, true, (49087/200000)⟩, ⟨148, true, (83969/500000)⟩, ⟨239, true, (74919/500000)⟩, ⟨145, true, (333473/1000000)⟩, ⟨389, true, (1153/3125)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, true, (155841/1000000)⟩, ⟨479, true, (108197/1000000)⟩, ⟨267, true, (103751/1000000)⟩, ⟨45, true, (49087/200000)⟩, ⟨148, true, (83969/500000)⟩, ⟨239, true, (74919/500000)⟩, ⟨145, true, (333473/1000000)⟩, ⟨378, true, (319219/1000000)⟩, ⟨349, true, (181457/500000)⟩, ⟨347, true, (31511/100000)⟩, ⟨69, true, (167449/500000)⟩, ⟨18, true, (177789/500000)⟩, ⟨78, true, (364127/1000000)⟩, ⟨67, true, (74449/500000)⟩, ⟨16, true, (84789/500000)⟩, ⟨467, true, (12911/100000)⟩, ⟨368, true, (12311/100000)⟩, ⟨169, false, (493617/1000000)⟩, ⟨134, false, (83319/125000)⟩, ⟨149, true, (29419/100000)⟩, ⟨489, true, (109953/1000000)⟩, ⟨136, true, (4583/40000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨89, false, (35011/40000)⟩, ⟨18, false, (75053/100000)⟩, ⟨15, false, (65252504207/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (130581/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112295130001/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530641/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 17, 19, 21, 22, 23, 28, 29, 36, 47, 49, 50, 51, 52, 53, 55, 56, 57, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [19, 16, 25, 38, 8, 35, 18], ⟨689, true, (152903/1000000)⟩⟩, ⟨.polynomial 61, [54, 31, 0], ⟨69, false, (157343/250000)⟩⟩, ⟨.polynomial 58, [41, 3, 36], ⟨149, true, (294197/1000000)⟩⟩, ⟨.polynomial 33, [9], ⟨134, false, (666527/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [36, 41, 59, 61, 63, 45, 8], ⟨478, true, (130189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [36, 40, 58, 19, 8, 11, 46], ⟨456, true, (70843/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 39, 58, 19, 57, 5], ⟨789, true, (125143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [37, 6, 17, 60, 70, 57, 12], ⟨236, true, (99039/1000000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (99039/1000000)⟩, ⟨789, true, (125143/1000000)⟩, ⟨456, true, (70843/500000)⟩, ⟨478, true, (130189/1000000)⟩, ⟨134, false, (666527/1000000)⟩, ⟨149, true, (294197/1000000)⟩, ⟨69, false, (157343/250000)⟩, ⟨689, true, (152903/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [38, 1, 60, 20, 71, 58, 13], ⟨237, true, (23329/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [31, 24, 11, 57, 59, 54, 16], ⟨368, true, (1539/12500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [38, 45, 0, 31, 19, 49, 5], ⟨467, true, (129111/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [39, 46, 1, 32, 19, 8, 31], ⟨469, true, (176923/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [39, 11, 55, 2, 36, 23, 66], ⟨16, true, (21201/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [39, 47, 14, 52, 73, 0, 23], ⟨67, true, (37229/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 48, 15, 53, 52, 49, 13], ⟨678, true, (51559/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [32, 48, 49, 38, 21, 9, 55], ⟨457, true, (147479/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (147479/1000000)⟩, ⟨678, true, (51559/500000)⟩, ⟨67, true, (37229/250000)⟩, ⟨16, true, (21201/125000)⟩, ⟨469, true, (176923/1000000)⟩, ⟨467, true, (129111/1000000)⟩, ⟨368, true, (1539/12500)⟩, ⟨237, true, (23329/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [3, 69, 51], ⟨18, true, (44451/125000)⟩⟩, ⟨.polynomial 38, [3, 69, 50], ⟨69, true, (83729/250000)⟩⟩, ⟨.polynomial 41, [64, 62, 7], ⟨347, true, (315111/1000000)⟩⟩, ⟨.polynomial 42, [65, 62, 7], ⟨349, true, (362923/1000000)⟩⟩, ⟨.polynomial 44, [64, 10, 5], ⟨378, true, (159619/500000)⟩⟩, ⟨.polynomial 46, [5, 60, 58], ⟨145, true, (333479/1000000)⟩⟩, ⟨.polynomial 5, [83, 0, 80, 69, 51], ⟨45, true, (245439/1000000)⟩⟩, ⟨.polynomial 60, [15, 62, 67, 72, 14, 23, 19], ⟨267, true, (20753/200000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (20753/200000)⟩, ⟨45, true, (245439/1000000)⟩, ⟨145, true, (333479/1000000)⟩, ⟨378, true, (159619/500000)⟩, ⟨349, true, (362923/1000000)⟩, ⟨347, true, (315111/1000000)⟩, ⟨69, true, (83729/250000)⟩, ⟨18, true, (44451/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨267, true, (20753/200000)⟩, ⟨45, true, (245439/1000000)⟩, ⟨145, true, (333479/1000000)⟩, ⟨378, true, (159619/500000)⟩, ⟨349, true, (362923/1000000)⟩, ⟨347, true, (315111/1000000)⟩, ⟨69, true, (83729/250000)⟩, ⟨18, true, (44451/125000)⟩, ⟨16, true, (21201/125000)⟩, ⟨467, true, (129111/1000000)⟩, ⟨368, true, (1539/12500)⟩, ⟨134, false, (666527/1000000)⟩, ⟨149, true, (294197/1000000)⟩, ⟨169, false, (493617/1000000)⟩, ⟨489, true, (109953/1000000)⟩, ⟨136, true, (4583/40000)⟩, ⟨247, false, (349237/500000)⟩, ⟨167, true, (25153/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (343539/1000000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (869419/1000000)⟩, ⟨18, false, (75053/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 14, 20, 21, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 74, 75, 76, 77, 78, 80, 83, 84, 86, 87] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [5, 28, 34, 2, 4, 29, 23], ⟨479, true, (108199/1000000)⟩⟩, ⟨.polynomial 55, [13, 11, 20, 31, 5, 28, 12], ⟨689, true, (30583/200000)⟩⟩, ⟨.polynomial 58, [33, 1, 28], ⟨149, true, (294199/1000000)⟩⟩, ⟨.polynomial 33, [5], ⟨134, false, (666521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [28, 31, 46, 12, 5, 6, 37], ⟨456, true, (141687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [21, 14, 5, 43, 44, 41, 8], ⟨368, true, (123123/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [28, 33, 0, 21, 10, 3, 20], ⟨469, true, (7077/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [28, 5, 42, 1, 25, 14, 50], ⟨16, true, (33923/200000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (33923/200000)⟩, ⟨469, true, (7077/40000)⟩, ⟨368, true, (123123/1000000)⟩, ⟨456, true, (141687/1000000)⟩, ⟨134, false, (666521/1000000)⟩, ⟨149, true, (294199/1000000)⟩, ⟨689, true, (30583/200000)⟩, ⟨479, true, (108199/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [28, 34, 7, 39, 54, 0, 14], ⟨67, true, (148921/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [22, 34, 35, 26, 11, 4, 41], ⟨457, true, (3687/25000)⟩⟩, ⟨.polynomial 37, [2, 52, 37], ⟨18, true, (71123/200000)⟩⟩, ⟨.polynomial 38, [2, 52, 36], ⟨69, true, (334921/1000000)⟩⟩, ⟨.polynomial 42, [49, 47, 5], ⟨349, true, (14517/40000)⟩⟩, ⟨.polynomial 46, [3, 44, 42], ⟨145, true, (8337/25000)⟩⟩, ⟨.polynomial 55, [11, 8, 33, 44, 1, 41, 10], ⟨689, true, (152919/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨134, false, (16663/25000)⟩⟩]
def state45 : List Endpoint := [⟨134, false, (16663/25000)⟩, ⟨689, true, (152919/1000000)⟩, ⟨145, true, (8337/25000)⟩, ⟨349, true, (14517/40000)⟩, ⟨69, true, (334921/1000000)⟩, ⟨18, true, (71123/200000)⟩, ⟨457, true, (3687/25000)⟩, ⟨67, true, (148921/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨134, false, (16663/25000)⟩, ⟨689, true, (152919/1000000)⟩, ⟨69, true, (334921/1000000)⟩, ⟨18, true, (71123/200000)⟩, ⟨368, true, (123123/1000000)⟩, ⟨479, true, (108199/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (275278889871/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 4, 5, 10, 15, 34, 36, 37, 41, 42, 43, 44, 45, 46, 47, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [8, 1, 16, 4, 6, 3, 22], ⟨16, true, (169617/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [8, 11, 6, 16, 26, 0, 3], ⟨67, true, (74461/500000)⟩⟩, ⟨.polynomial 37, [1, 23, 13], ⟨18, true, (355617/1000000)⟩⟩, ⟨.polynomial 38, [1, 23, 12], ⟨69, true, (167461/500000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (167461/500000)⟩, ⟨18, true, (355617/1000000)⟩, ⟨67, true, (74461/500000)⟩, ⟨16, true, (169617/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-355617/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((16663/25000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-167461/500000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (355617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((355617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (16663/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((16663/25000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (167461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((167461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62471/500000),(93007/200000)), ((15497/125000),(552289/1000000)), ((530811/1000000),(434131/500000)), ((84929/200000),(830893/1000000)), ((530811/1000000),(434131/500000)), ((480559/1000000),(218763/250000)), ((91023/250000),(434131/500000)), ((209973/1000000),(664427/1000000)), ((165363/1000000),(564663/1000000)), ((541977/1000000),(171617/200000)), ((396543/500000),1), ((31237/250000),(275993/500000)), ((15497/125000),(274723/500000)), ((409469/500000),1)]

def box0 : Box := [((124747/1000000),(93157/200000)), ((15489/125000),(138879/250000)), ((530641/1000000),(869419/1000000)), ((424609/1000000),(415589/500000)), ((530641/1000000),(869419/1000000)), ((120091/250000),(175051/200000)), ((178897/500000),(869419/1000000)), ((209083/1000000),(13379/20000)), ((33051/200000),(7073/12500)), ((67693/125000),(430211/500000)), ((792899/1000000),1), ((124747/1000000),(139481/250000)), ((15489/125000),(110131/200000)), ((409367/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124747/1000000)⟩, ⟨1,11,false,(139481/250000)⟩, ⟨2,10,true,(792899/1000000)⟩, ⟨2,13,true,(409367/500000)⟩, ⟨3,5,true,(120091/250000)⟩, ⟨4,12,false,(110131/200000)⟩, ⟨5,11,true,(124747/1000000)⟩, ⟨6,3,false,(415589/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124747/1000000),(93157/200000)), ((15489/125000),(138879/250000)), ((530641/1000000),(868353/1000000)), ((424609/1000000),(415589/500000)), ((530641/1000000),(869419/1000000)), ((120091/250000),(175051/200000)), ((45357/125000),(868353/1000000)), ((13099/62500),(66711/100000)), ((1653/10000),(7073/12500)), ((108363/200000),(85921/100000)), ((792899/1000000),1), ((124747/1000000),(139481/250000)), ((15489/125000),(110131/200000)), ((409367/500000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(868353/1000000)⟩, ⟨8,9,false,(85921/100000)⟩, ⟨9,9,true,(108363/200000)⟩, ⟨10,7,true,(13099/62500)⟩, ⟨11,8,true,(1653/10000)⟩, ⟨12,6,true,(45357/125000)⟩, ⟨13,7,false,(66711/100000)⟩, ⟨14,2,false,(868353/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124747/1000000),(232549/500000)), ((24789/200000),(552443/1000000)), ((530641/1000000),(868353/1000000)), ((42463/100000),(415589/500000)), ((106137/200000),(868353/1000000)), ((120091/250000),(35003/40000)), ((45357/125000),(868353/1000000)), ((13099/62500),(66711/100000)), ((1653/10000),(7073/12500)), ((108363/200000),(85921/100000)), ((792899/1000000),1), ((124747/1000000),(139481/250000)), ((24789/200000),(110131/200000)), ((409367/500000),1)]
def cutGroup2 : List Cut := [⟨15,4,false,(868353/1000000)⟩, ⟨16,5,false,(35003/40000)⟩, ⟨17,12,true,(24789/200000)⟩, ⟨18,1,true,(24789/200000)⟩, ⟨19,1,false,(552443/1000000)⟩, ⟨19,3,true,(42463/100000)⟩, ⟨20,0,false,(232549/500000)⟩, ⟨20,4,true,(106137/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124931/1000000),(232549/500000)), ((15497/125000),(552443/1000000)), ((106137/200000),(868353/1000000)), ((42463/100000),(415589/500000)), ((106137/200000),(868353/1000000)), ((120137/250000),(35003/40000)), ((45357/125000),(868353/1000000)), ((13099/62500),(66711/100000)), ((1653/10000),(5657/10000)), ((108363/200000),(85921/100000)), ((198241/250000),1), ((124747/1000000),(276089/500000)), ((24789/200000),(110131/200000)), ((818829/1000000),1)]
def cutGroup3 : List Cut := [⟨21,8,false,(5657/10000)⟩, ⟨22,2,true,(106137/200000)⟩, ⟨0,0,true,(124931/1000000)⟩, ⟨23,1,true,(15497/125000)⟩, ⟨1,11,false,(276089/500000)⟩, ⟨2,10,true,(198241/250000)⟩, ⟨2,13,true,(818829/1000000)⟩, ⟨3,5,true,(120137/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124931/1000000),(232549/500000)), ((15497/125000),(552443/1000000)), ((106137/200000),(434159/500000)), ((42463/100000),(415493/500000)), ((106137/200000),(868353/1000000)), ((120137/250000),(109383/125000)), ((45357/125000),(434141/500000)), ((13099/62500),(66711/100000)), ((1653/10000),(5657/10000)), ((108363/200000),(859029/1000000)), ((198241/250000),1), ((15617/125000),(276089/500000)), ((15497/125000),(549521/1000000)), ((818829/1000000),1)]
def cutGroup4 : List Cut := [⟨4,12,false,(549521/1000000)⟩, ⟨24,12,true,(15497/125000)⟩, ⟨5,11,true,(15617/125000)⟩, ⟨25,2,false,(434159/500000)⟩, ⟨6,3,false,(415493/500000)⟩, ⟨26,5,false,(109383/125000)⟩, ⟨7,6,false,(434141/500000)⟩, ⟨8,9,false,(859029/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62471/500000),(232549/500000)), ((15497/125000),(552443/1000000)), ((106137/200000),(434141/500000)), ((42463/100000),(415493/500000)), ((106137/200000),(434159/500000)), ((120137/250000),(109383/125000)), ((363971/1000000),(434141/500000)), ((209907/1000000),(664543/1000000)), ((165353/1000000),(5657/10000)), ((108383/200000),(859029/1000000)), ((198241/250000),1), ((15617/125000),(276089/500000)), ((15497/125000),(549521/1000000)), ((818829/1000000),1)]
def cutGroup5 : List Cut := [⟨9,9,true,(108383/200000)⟩, ⟨10,7,true,(209907/1000000)⟩, ⟨11,8,true,(165353/1000000)⟩, ⟨12,6,true,(363971/1000000)⟩, ⟨13,7,false,(664543/1000000)⟩, ⟨27,4,false,(434159/500000)⟩, ⟨28,0,true,(62471/500000)⟩, ⟨14,2,false,(434141/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62471/500000),(465047/1000000)), ((15497/125000),(27617/50000)), ((530811/1000000),(434141/500000)), ((84929/200000),(415493/500000)), ((530811/1000000),(434141/500000)), ((120137/250000),(218763/250000)), ((363971/1000000),(434141/500000)), ((209907/1000000),(664543/1000000)), ((165353/1000000),(141207/250000)), ((108383/200000),(859029/1000000)), ((198241/250000),1), ((15617/125000),(276089/500000)), ((15497/125000),(549521/1000000)), ((818829/1000000),1)]
def cutGroup6 : List Cut := [⟨15,4,false,(434141/500000)⟩, ⟨16,5,false,(218763/250000)⟩, ⟨19,1,false,(27617/50000)⟩, ⟨19,3,true,(84929/200000)⟩, ⟨20,0,false,(465047/1000000)⟩, ⟨20,4,true,(530811/1000000)⟩, ⟨21,8,false,(141207/250000)⟩, ⟨22,2,true,(530811/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62471/500000),(465047/1000000)), ((15497/125000),(27617/50000)), ((530811/1000000),(434141/500000)), ((84929/200000),(830893/1000000)), ((530811/1000000),(434141/500000)), ((480559/1000000),(218763/250000)), ((363971/1000000),(434131/500000)), ((209907/1000000),(664543/1000000)), ((165353/1000000),(141207/250000)), ((108383/200000),(859029/1000000)), ((396543/500000),1), ((31237/250000),(275993/500000)), ((15497/125000),(274723/500000)), ((409469/500000),1)]
def cutGroup7 : List Cut := [⟨1,11,false,(275993/500000)⟩, ⟨2,10,true,(396543/500000)⟩, ⟨2,13,true,(409469/500000)⟩, ⟨3,5,true,(480559/1000000)⟩, ⟨4,12,false,(274723/500000)⟩, ⟨5,11,true,(31237/250000)⟩, ⟨6,3,false,(830893/1000000)⟩, ⟨7,6,false,(434131/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62471/500000),(465047/1000000)), ((15497/125000),(27617/50000)), ((530811/1000000),(434131/500000)), ((84929/200000),(830893/1000000)), ((530811/1000000),(434131/500000)), ((480559/1000000),(218763/250000)), ((91023/250000),(434131/500000)), ((209973/1000000),(664427/1000000)), ((165363/1000000),(141207/250000)), ((541977/1000000),(171617/200000)), ((396543/500000),1), ((31237/250000),(275993/500000)), ((15497/125000),(274723/500000)), ((409469/500000),1)]
def cutGroup8 : List Cut := [⟨8,9,false,(171617/200000)⟩, ⟨9,9,true,(541977/1000000)⟩, ⟨10,7,true,(209973/1000000)⟩, ⟨11,8,true,(165363/1000000)⟩, ⟨12,6,true,(91023/250000)⟩, ⟨13,7,false,(664427/1000000)⟩, ⟨14,2,false,(434131/500000)⟩, ⟨15,4,false,(434131/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨19,1,false,(552289/1000000)⟩, ⟨20,0,false,(93007/200000)⟩, ⟨21,8,false,(564663/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact coordinate_bounds p hbox hs hstate46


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpmmpp
