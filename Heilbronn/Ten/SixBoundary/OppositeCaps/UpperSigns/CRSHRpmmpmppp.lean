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

/-! The scalar contradiction of the CR/SH route Rpmmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmppp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht5 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb20 := (Bracket.fact (3,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb20 = some (Bracket.fact (6,2,9) false))
  let tb21 := (Bracket.fact (6,2,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (76042307598799/251000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (343758939713/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((343758939713/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (49064331/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((49064331/125500000))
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
    cap_seed hs (3,4,8) false (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((88892181/251000000))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cap_seed hs (0,2,8) true (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((321200918117/605000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,5,1) true (76042307598799/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-76042307598799/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (261241060287/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-261241060287/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (1,[469, 28]), (-1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 1 0 3 6 7
def clause : Clause := [[(-1,[36, 147]), (-1,[367, 14]), (1,[67, 134]), (-1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,1,7,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(-1,[23, 367]), (1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,7,6,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    signed_clause hs C87.terms (by
      have h := p.upper_area.2
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 79, 87, 83, 24], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 1, [58, 45, 55, 47, 10], ⟨148, true, (69757/500000)⟩⟩, ⟨.polynomial 2, [85, 48, 81, 60, 9], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 3, [90, 49, 82, 67, 14], ⟨14, true, (10903/62500)⟩⟩, ⟨.polynomial 4, [68, 40, 64, 46, 6], ⟨127, true, (29791/250000)⟩⟩, ⟨.polynomial 5, [62, 41, 58, 47, 7], ⟨137, true, (155083/1000000)⟩⟩, ⟨.polynomial 6, [87, 50, 83, 60, 12], ⟨48, true, (98491/1000000)⟩⟩, ⟨.polynomial 7, [43, 91, 49, 90, 52, 6, 9], ⟨37, true, (74729/500000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (74729/500000)⟩, ⟨48, true, (98491/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩, ⟨14, true, (10903/62500)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨13, true, (54497/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 78, 57, 93, 73, 81, 27], ⟨269, true, (3363/31250)⟩⟩, ⟨.polynomial 9, [72, 79, 0, 2, 70, 82, 32], ⟨469, true, (117709/1000000)⟩⟩, ⟨.polynomial 10, [83, 71, 80, 73, 82, 72, 35], ⟨689, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [41, 80, 60, 75, 63, 74, 23], ⟨136, true, (52511/500000)⟩⟩, ⟨.polynomial 12, [95, 54, 91, 67, 11, 57, 19], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 13, [102, 49, 77, 91, 100, 58, 31], ⟨257, true, (24819/250000)⟩⟩, ⟨.polynomial 14, [97, 45, 93, 65, 13, 48, 21], ⟨67, true, (12171/125000)⟩⟩, ⟨.polynomial 15, [73, 88, 12, 65, 98, 55, 36], ⟨568, true, (6057/62500)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (6057/62500)⟩, ⟨67, true, (12171/125000)⟩, ⟨257, true, (24819/250000)⟩, ⟨47, true, (78287/500000)⟩, ⟨136, true, (52511/500000)⟩, ⟨689, true, (112813/1000000)⟩, ⟨469, true, (117709/1000000)⟩, ⟨269, true, (3363/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 89, 95, 66, 15, 0, 36], ⟨168, true, (48927/500000)⟩⟩, ⟨.polynomial 17, [100, 46, 96, 65, 16, 50, 24], ⟨78, true, (78287/500000)⟩⟩, ⟨.polynomial 18, [10, 89, 65], ⟨39, true, (167729/500000)⟩⟩, ⟨.polynomial 19, [6, 90, 57], ⟨49, true, (171287/500000)⟩⟩, ⟨.polynomial 20, [5, 91, 47], ⟨69, true, (35421/125000)⟩⟩, ⟨.polynomial 21, [3, 92, 47], ⟨89, true, (171287/500000)⟩⟩, ⟨.polynomial 22, [8, 17, 58], ⟨125, true, (3893/12500)⟩⟩, ⟨.polynomial 23, [79, 72, 13], ⟨349, true, (303709/1000000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (303709/1000000)⟩, ⟨125, true, (3893/12500)⟩, ⟨89, true, (171287/500000)⟩, ⟨69, true, (35421/125000)⟩, ⟨49, true, (171287/500000)⟩, ⟨39, true, (167729/500000)⟩, ⟨78, true, (78287/500000)⟩, ⟨168, true, (48927/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 71, 52], ⟨139, true, (341083/1000000)⟩⟩, ⟨.polynomial 25, [75, 74, 14], ⟨389, true, (298813/1000000)⟩⟩, ⟨.polynomial 26, [5, 48], ⟨269, true, (123933/1000000)⟩⟩, ⟨.polynomial 27, [82, 36], ⟨357, true, (18841/125000)⟩⟩, ⟨.polynomial 28, [107], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 29, [75], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [55, 93, 110, 116, 111, 96, 84], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [54, 90, 104, 117, 121, 50], ⟨36, false, (87299/250000)⟩⟩]
def state3 : List Endpoint := [⟨36, false, (87299/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨357, true, (18841/125000)⟩, ⟨269, true, (123933/1000000)⟩, ⟨389, true, (298813/1000000)⟩, ⟨139, true, (341083/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [55, 91, 105, 118, 28, 96, 30], ⟨146, true, (196833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 2, 106, 115, 20, 88, 72], ⟨467, true, (137089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [53, 3, 107, 116, 14, 10, 71], ⟨469, true, (18021/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 4, 108, 117, 110, 29, 64], ⟨167, true, (51631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [55, 5, 109, 118, 14, 10], ⟨689, true, (30323/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [54, 75, 108, 24, 110, 77, 0], ⟨678, true, (98277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [50, 3, 11, 101, 48, 38], ⟨169, false, (256733/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [50, 75, 34, 25, 54, 48, 9], ⟨347, false, (678651/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, false, (678651/1000000)⟩, ⟨169, false, (256733/500000)⟩, ⟨678, true, (98277/1000000)⟩, ⟨689, true, (30323/250000)⟩, ⟨167, true, (51631/500000)⟩, ⟨469, true, (18021/100000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨146, true, (196833/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, false, (678651/1000000)⟩, ⟨169, false, (256733/500000)⟩, ⟨678, true, (98277/1000000)⟩, ⟨689, true, (30323/250000)⟩, ⟨167, true, (51631/500000)⟩, ⟨469, true, (18021/100000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨146, true, (196833/1000000)⟩, ⟨36, false, (87299/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨357, true, (18841/125000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨125, true, (3893/12500)⟩, ⟨39, true, (167729/500000)⟩, ⟨168, true, (48927/500000)⟩, ⟨257, true, (24819/250000)⟩, ⟨136, true, (52511/500000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩, ⟨148, true, (69757/500000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 21, 23, 26, 28, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 58, 59, 60, 61, 63, 65, 67, 68, 72, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 89, 91, 93, 94, 96, 97, 98, 99, 103, 104, 106, 107, 108, 109, 111, 113, 114, 115, 116, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 6, 58, 61, 69, 66, 20], ⟨126, true, (143013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [30, 48, 20, 13, 87, 85, 84], ⟨27, true, (107273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [31, 49, 21, 14, 30, 29], ⟨378, false, (577921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [30, 19, 12, 21, 66, 58, 57], ⟨456, true, (129153/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [30, 48, 60, 23, 67, 59, 57], ⟨457, true, (122181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [2, 7, 14, 63, 91, 3, 87], ⟨26, true, (125847/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [31, 9, 63, 15, 85, 21], ⟨36, true, (47503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [31, 54, 59, 2, 92, 91, 90], ⟨27, true, (17031/125000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (17031/125000)⟩, ⟨36, true, (47503/500000)⟩, ⟨26, true, (125847/1000000)⟩, ⟨457, true, (122181/1000000)⟩, ⟨456, true, (129153/1000000)⟩, ⟨378, false, (577921/1000000)⟩, ⟨27, true, (107273/1000000)⟩, ⟨126, true, (143013/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 55, 60, 3, 89, 88, 19], ⟨37, true, (64057/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [33, 56, 61, 4, 75, 23], ⟨127, true, (6027/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 57, 62, 5, 41, 20], ⟨347, false, (281707/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [35, 58, 63, 6, 74, 40], ⟨357, false, (286081/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 56, 61, 64, 62, 28, 15], ⟨678, true, (3937/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 56, 57, 17, 68, 9, 66], ⟨457, true, (33309/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [15, 57, 58, 18, 35, 64, 62], ⟨478, true, (6339/62500)⟩⟩, ⟨.polynomial 30, [100, 50], ⟨25, true, (87459/500000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (87459/500000)⟩, ⟨478, true, (6339/62500)⟩, ⟨457, true, (33309/250000)⟩, ⟨678, true, (3937/40000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (281707/500000)⟩, ⟨127, true, (6027/50000)⟩, ⟨37, true, (64057/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 31, [96, 54], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 32, [11, 95, 82], ⟨24, true, (311847/1000000)⟩⟩, ⟨.polynomial 33, [12, 90, 82], ⟨28, true, (311847/1000000)⟩⟩, ⟨.polynomial 34, [12, 91, 28], ⟨38, true, (12243/40000)⟩⟩, ⟨.polynomial 35, [11, 91, 76], ⟨39, true, (101257/200000)⟩⟩, ⟨.polynomial 36, [86, 20, 28], ⟨124, true, (216423/500000)⟩⟩, ⟨.polynomial 37, [39, 12, 69], ⟨125, true, (19551/62500)⟩⟩, ⟨.polynomial 38, [84, 81, 29], ⟨347, true, (323089/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (323089/1000000)⟩, ⟨125, true, (19551/62500)⟩, ⟨124, true, (216423/500000)⟩, ⟨39, true, (101257/200000)⟩, ⟨38, true, (12243/40000)⟩, ⟨28, true, (311847/1000000)⟩, ⟨24, true, (311847/1000000)⟩, ⟨58, true, (245491/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [85, 81, 29], ⟨349, true, (36621/100000)⟩⟩, ⟨.polynomial 40, [43, 34, 41], ⟨138, true, (64189/200000)⟩⟩, ⟨.polynomial 41, [84, 35, 13], ⟨378, true, (154747/500000)⟩⟩, ⟨.polynomial 42, [13, 79, 74], ⟨145, true, (79809/250000)⟩⟩, ⟨.polynomial 43, [32, 72, 71], ⟨169, true, (144631/500000)⟩⟩, ⟨.polynomial 44, [115, 47, 40, 97, 37], ⟨123, true, (4091/40000)⟩⟩, ⟨.polynomial 45, [116, 87, 9, 98, 38], ⟨239, true, (31921/200000)⟩⟩, ⟨.polynomial 46, [11, 88, 10, 40, 56], ⟨36, true, (63943/500000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (63943/500000)⟩, ⟨239, true, (31921/200000)⟩, ⟨123, true, (4091/40000)⟩, ⟨169, true, (144631/500000)⟩, ⟨145, true, (79809/250000)⟩, ⟨378, true, (154747/500000)⟩, ⟨138, true, (64189/200000)⟩, ⟨349, true, (36621/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (63943/500000)⟩, ⟨239, true, (31921/200000)⟩, ⟨123, true, (4091/40000)⟩, ⟨169, true, (144631/500000)⟩, ⟨145, true, (79809/250000)⟩, ⟨378, true, (154747/500000)⟩, ⟨138, true, (64189/200000)⟩, ⟨349, true, (36621/100000)⟩, ⟨347, true, (323089/1000000)⟩, ⟨125, true, (19551/62500)⟩, ⟨124, true, (216423/500000)⟩, ⟨39, true, (101257/200000)⟩, ⟨38, true, (12243/40000)⟩, ⟨28, true, (311847/1000000)⟩, ⟨24, true, (311847/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨478, true, (6339/62500)⟩, ⟨457, true, (33309/250000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (281707/500000)⟩, ⟨37, true, (64057/200000)⟩, ⟨27, true, (17031/125000)⟩, ⟨126, true, (143013/1000000)⟩, ⟨167, true, (51631/500000)⟩, ⟨469, true, (18021/100000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨146, true, (196833/1000000)⟩, ⟨36, false, (87299/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 31, 36, 37, 38, 39, 40, 41, 42, 43, 45, 51, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 112, 115, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [71, 6, 69, 68, 30], ⟨358, true, (61649/500000)⟩⟩, ⟨.polynomial 1, [71, 65, 70, 5, 43], ⟨148, true, (14747/100000)⟩⟩, ⟨.polynomial 2, [86, 6, 85, 73, 42], ⟨45, true, (23223/100000)⟩⟩, ⟨.polynomial 48, [34, 7, 86, 73, 43], ⟨14, true, (237399/1000000)⟩⟩, ⟨.polynomial 4, [14, 62, 13, 66, 40], ⟨127, true, (30233/250000)⟩⟩, ⟨.polynomial 6, [17, 69, 20, 74, 44], ⟨48, true, (109063/1000000)⟩⟩, ⟨.polynomial 11, [9, 82, 72, 16, 38, 79, 50], ⟨136, true, (112809/1000000)⟩⟩, ⟨.polynomial 49, [79, 18, 85, 8, 20, 73, 44], ⟨26, true, (131781/1000000)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (131781/1000000)⟩, ⟨136, true, (112809/1000000)⟩, ⟨48, true, (109063/1000000)⟩, ⟨127, true, (30233/250000)⟩, ⟨14, true, (237399/1000000)⟩, ⟨45, true, (23223/100000)⟩, ⟨148, true, (14747/100000)⟩, ⟨358, true, (61649/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [68, 19, 86, 15, 2, 74, 45], ⟨46, true, (16537/125000)⟩⟩, ⟨.polynomial 51, [93, 7, 8, 5, 21, 13, 39], ⟨58, true, (142227/500000)⟩⟩, ⟨.polynomial 52, [10, 72, 77, 6, 31, 37, 40], ⟨67, true, (26911/200000)⟩⟩, ⟨.polynomial 53, [32, 9, 16, 7, 23, 73, 41], ⟨78, true, (103447/500000)⟩⟩, ⟨.polynomial 54, [98, 72, 86, 3, 24, 85, 64], ⟨346, true, (2327/25000)⟩⟩, ⟨.polynomial 12, [97, 75, 96, 21, 44, 31, 53], ⟨47, true, (100727/500000)⟩⟩, ⟨.polynomial 55, [22, 71, 79, 18, 21, 72, 54], ⟨479, true, (10701/100000)⟩⟩, ⟨.polynomial 13, [29, 73, 25, 97, 100, 33, 63], ⟨257, true, (108431/1000000)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (108431/1000000)⟩, ⟨479, true, (10701/100000)⟩, ⟨47, true, (100727/500000)⟩, ⟨346, true, (2327/25000)⟩, ⟨78, true, (103447/500000)⟩, ⟨67, true, (26911/200000)⟩, ⟨58, true, (142227/500000)⟩, ⟨46, true, (16537/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [87, 94, 13, 45, 100, 76, 67], ⟨568, true, (53347/500000)⟩⟩, ⟨.polynomial 16, [85, 95, 100, 46, 48, 0, 67], ⟨168, true, (25549/200000)⟩⟩, ⟨.polynomial 56, [89, 0, 22, 47, 86, 78, 48], ⟨568, true, (1781/12500)⟩⟩, ⟨.polynomial 57, [80, 48, 51, 79, 26, 1, 49], ⟨689, true, (154567/1000000)⟩⟩, ⟨.polynomial 58, [12, 11, 93], ⟨24, true, (357077/1000000)⟩⟩, ⟨.polynomial 59, [21, 12, 8], ⟨34, true, (176631/500000)⟩⟩, ⟨.polynomial 60, [22, 100, 51], ⟨38, true, (67791/200000)⟩⟩, ⟨.polynomial 19, [9, 100, 8], ⟨49, true, (50183/125000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (50183/125000)⟩, ⟨38, true, (67791/200000)⟩, ⟨34, true, (176631/500000)⟩, ⟨24, true, (357077/1000000)⟩, ⟨689, true, (154567/1000000)⟩, ⟨568, true, (1781/12500)⟩, ⟨168, true, (25549/200000)⟩, ⟨568, true, (53347/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [13, 101, 78], ⟨69, true, (64111/200000)⟩⟩, ⟨.polynomial 22, [9, 20, 83], ⟨125, true, (322363/1000000)⟩⟩, ⟨.polynomial 61, [13, 93, 52], ⟨347, true, (323169/1000000)⟩⟩, ⟨.polynomial 23, [14, 93, 52], ⟨349, true, (36629/100000)⟩⟩, ⟨.polynomial 62, [90, 13, 83], ⟨149, true, (29301/100000)⟩⟩, ⟨.polynomial 63, [60, 57], ⟨16, true, (45941/250000)⟩⟩, ⟨.polynomial 27, [3, 72], ⟨357, true, (17459/100000)⟩⟩, ⟨.polynomial 29, [35], ⟨134, false, (170191/250000)⟩⟩]
def state12 : List Endpoint := [⟨134, false, (170191/250000)⟩, ⟨357, true, (17459/100000)⟩, ⟨16, true, (45941/250000)⟩, ⟨149, true, (29301/100000)⟩, ⟨349, true, (36629/100000)⟩, ⟨347, true, (323169/1000000)⟩, ⟨125, true, (322363/1000000)⟩, ⟨69, true, (64111/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 105, 23, 24, 9, 106, 101], ⟨368, true, (2523/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [82, 0, 111, 33, 82], ⟨36, false, (343433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [83, 1, 112, 34, 30, 104, 32], ⟨146, true, (53443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [84, 2, 113, 35, 21, 8, 52], ⟨467, true, (16051/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 3, 114, 36, 12, 8, 95], ⟨469, true, (41469/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [82, 2, 60, 110, 80, 71], ⟨169, false, (102661/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [58, 2, 105, 25, 124, 17, 60], ⟨26, true, (71867/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [59, 3, 106, 26, 41, 49, 34], ⟨126, true, (159923/1000000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (159923/1000000)⟩, ⟨26, true, (71867/500000)⟩, ⟨169, false, (102661/200000)⟩, ⟨469, true, (41469/200000)⟩, ⟨467, true, (16051/100000)⟩, ⟨146, true, (53443/250000)⟩, ⟨36, false, (343433/1000000)⟩, ⟨368, true, (2523/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨126, true, (159923/1000000)⟩, ⟨26, true, (71867/500000)⟩, ⟨169, false, (102661/200000)⟩, ⟨469, true, (41469/200000)⟩, ⟨467, true, (16051/100000)⟩, ⟨146, true, (53443/250000)⟩, ⟨36, false, (343433/1000000)⟩, ⟨368, true, (2523/20000)⟩, ⟨134, false, (170191/250000)⟩, ⟨357, true, (17459/100000)⟩, ⟨16, true, (45941/250000)⟩, ⟨149, true, (29301/100000)⟩, ⟨125, true, (322363/1000000)⟩, ⟨69, true, (64111/200000)⟩, ⟨38, true, (67791/200000)⟩, ⟨34, true, (176631/500000)⟩, ⟨24, true, (357077/1000000)⟩, ⟨689, true, (154567/1000000)⟩, ⟨568, true, (1781/12500)⟩, ⟨168, true, (25549/200000)⟩, ⟨257, true, (108431/1000000)⟩, ⟨479, true, (10701/100000)⟩, ⟨346, true, (2327/25000)⟩, ⟨78, true, (103447/500000)⟩, ⟨58, true, (142227/500000)⟩, ⟨46, true, (16537/125000)⟩, ⟨136, true, (112809/1000000)⟩, ⟨148, true, (14747/100000)⟩, ⟨169, true, (144631/500000)⟩, ⟨145, true, (79809/250000)⟩, ⟨124, true, (216423/500000)⟩, ⟨39, true, (101257/200000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (33309/250000)⟩, ⟨357, false, (286081/500000)⟩, ⟨167, true, (51631/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 33, 38, 43, 44, 50, 51, 56, 58, 59, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 63, 38, 9, 72, 67, 27], ⟨478, true, (103849/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [44, 20, 8, 27, 75, 30, 68], ⟨456, true, (140009/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [44, 19, 71, 9, 16, 33], ⟨36, true, (138247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 66, 68, 36, 19, 35, 91], ⟨27, true, (149113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 67, 69, 37, 19, 91, 40], ⟨37, true, (165849/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [46, 68, 70, 38, 35, 17], ⟨127, true, (1531/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 69, 71, 39, 53, 14], ⟨347, false, (536229/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 67, 28, 72, 32, 17, 20], ⟨67, true, (86401/500000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (86401/500000)⟩, ⟨347, false, (536229/1000000)⟩, ⟨127, true, (1531/12500)⟩, ⟨37, true, (165849/500000)⟩, ⟨27, true, (149113/1000000)⟩, ⟨36, true, (138247/1000000)⟩, ⟨456, true, (140009/1000000)⟩, ⟨478, true, (103849/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 68, 29, 73, 72, 27, 25], ⟨678, true, (5481/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 68, 69, 44, 38, 7, 75], ⟨457, true, (71253/500000)⟩⟩, ⟨.polynomial 30, [26, 61], ⟨25, true, (55967/250000)⟩⟩, ⟨.polynomial 32, [12, 36, 87], ⟨24, true, (36903/100000)⟩⟩, ⟨.polynomial 33, [13, 93, 87], ⟨28, true, (164867/500000)⟩⟩, ⟨.polynomial 34, [10, 94, 20], ⟨38, true, (357397/1000000)⟩⟩, ⟨.polynomial 35, [9, 94, 82], ⟨39, true, (258849/500000)⟩⟩, ⟨.polynomial 64, [7, 95, 74], ⟨69, true, (179401/500000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (179401/500000)⟩, ⟨39, true, (258849/500000)⟩, ⟨38, true, (357397/1000000)⟩, ⟨28, true, (164867/500000)⟩, ⟨24, true, (36903/100000)⟩, ⟨25, true, (55967/250000)⟩, ⟨457, true, (71253/500000)⟩, ⟨678, true, (5481/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [92, 16, 21], ⟨124, true, (93339/200000)⟩⟩, ⟨.polynomial 37, [37, 11, 80], ⟨125, true, (323911/1000000)⟩⟩, ⟨.polynomial 38, [40, 88, 22], ⟨347, true, (34659/100000)⟩⟩, ⟨.polynomial 39, [41, 88, 22], ⟨349, true, (15737/40000)⟩⟩, ⟨.polynomial 40, [46, 27, 39], ⟨138, true, (22919/62500)⟩⟩, ⟨.polynomial 41, [91, 28, 12], ⟨378, true, (32877/100000)⟩⟩, ⟨.polynomial 42, [12, 87, 85], ⟨145, true, (164253/500000)⟩⟩, ⟨.polynomial 65, [112, 2, 59, 100, 77], ⟨123, true, (5337/50000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (5337/50000)⟩, ⟨145, true, (164253/500000)⟩, ⟨378, true, (32877/100000)⟩, ⟨138, true, (22919/62500)⟩, ⟨349, true, (15737/40000)⟩, ⟨347, true, (34659/100000)⟩, ⟨125, true, (323911/1000000)⟩, ⟨124, true, (93339/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 66, [113, 94, 19, 102, 30], ⟨237, true, (57503/500000)⟩⟩, ⟨.polynomial 46, [11, 94, 10, 32, 67], ⟨36, true, (142819/1000000)⟩⟩, ⟨.polynomial 47, [100, 5, 98, 97, 34], ⟨358, true, (138887/1000000)⟩⟩, ⟨.polynomial 1, [100, 94, 99, 4, 74], ⟨148, true, (149303/1000000)⟩⟩, ⟨.polynomial 67, [100, 94, 8, 95, 75], ⟨489, true, (48091/500000)⟩⟩, ⟨.polynomial 48, [65, 6, 115, 102, 74], ⟨14, true, (4807/20000)⟩⟩, ⟨.polynomial 4, [13, 93, 12, 95, 71], ⟨127, true, (128221/1000000)⟩⟩, ⟨.polynomial 6, [17, 98, 55, 103, 75], ⟨48, true, (25383/200000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (25383/200000)⟩, ⟨127, true, (128221/1000000)⟩, ⟨14, true, (4807/20000)⟩, ⟨489, true, (48091/500000)⟩, ⟨148, true, (149303/1000000)⟩, ⟨358, true, (138887/1000000)⟩, ⟨36, true, (142819/1000000)⟩, ⟨237, true, (57503/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨48, true, (25383/200000)⟩, ⟨127, true, (128221/1000000)⟩, ⟨14, true, (4807/20000)⟩, ⟨489, true, (48091/500000)⟩, ⟨148, true, (149303/1000000)⟩, ⟨358, true, (138887/1000000)⟩, ⟨36, true, (142819/1000000)⟩, ⟨237, true, (57503/500000)⟩, ⟨123, true, (5337/50000)⟩, ⟨145, true, (164253/500000)⟩, ⟨378, true, (32877/100000)⟩, ⟨138, true, (22919/62500)⟩, ⟨349, true, (15737/40000)⟩, ⟨347, true, (34659/100000)⟩, ⟨124, true, (93339/200000)⟩, ⟨69, true, (179401/500000)⟩, ⟨39, true, (258849/500000)⟩, ⟨38, true, (357397/1000000)⟩, ⟨28, true, (164867/500000)⟩, ⟨24, true, (36903/100000)⟩, ⟨25, true, (55967/250000)⟩, ⟨457, true, (71253/500000)⟩, ⟨347, false, (536229/1000000)⟩, ⟨37, true, (165849/500000)⟩, ⟨27, true, (149113/1000000)⟩, ⟨478, true, (103849/1000000)⟩, ⟨126, true, (159923/1000000)⟩, ⟨469, true, (41469/200000)⟩, ⟨467, true, (16051/100000)⟩, ⟨146, true, (53443/250000)⟩, ⟨36, false, (343433/1000000)⟩, ⟨368, true, (2523/20000)⟩, ⟨134, false, (170191/250000)⟩, ⟨149, true, (29301/100000)⟩, ⟨568, true, (1781/12500)⟩, ⟨78, true, (103447/500000)⟩, ⟨46, true, (16537/125000)⟩, ⟨169, true, (144631/500000)⟩, ⟨357, false, (286081/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 31, 32, 35, 36, 37, 38, 39, 40, 43, 50, 55, 57, 60, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 68, [77, 35, 71, 18, 7, 80, 55], ⟨267, true, (107721/1000000)⟩⟩, ⟨.polynomial 11, [38, 79, 71, 15, 41, 76, 52], ⟨136, true, (291/2500)⟩⟩, ⟨.polynomial 69, [27, 79, 12, 77, 75, 1, 24], ⟨268, true, (5857/62500)⟩⟩, ⟨.polynomial 70, [22, 74, 78, 26, 39, 10, 25], ⟨26, true, (149903/1000000)⟩⟩, ⟨.polynomial 50, [69, 20, 84, 16, 4, 74, 48], ⟨46, true, (139909/1000000)⟩⟩, ⟨.polynomial 51, [91, 9, 10, 7, 22, 14, 37], ⟨58, true, (5276/15625)⟩⟩, ⟨.polynomial 54, [94, 71, 82, 1, 23, 81, 64], ⟨346, true, (25851/250000)⟩⟩, ⟨.polynomial 12, [93, 73, 92, 20, 46, 28, 54], ⟨47, true, (105943/500000)⟩⟩]
def state18 : List Endpoint := [⟨47, true, (105943/500000)⟩, ⟨346, true, (25851/250000)⟩, ⟨58, true, (5276/15625)⟩, ⟨46, true, (139909/1000000)⟩, ⟨26, true, (149903/1000000)⟩, ⟨268, true, (5857/62500)⟩, ⟨136, true, (291/2500)⟩, ⟨267, true, (107721/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [21, 71, 77, 17, 20, 72, 55], ⟨479, true, (56687/500000)⟩⟩, ⟨.polynomial 13, [28, 73, 23, 93, 96, 30, 63], ⟨257, true, (120819/1000000)⟩⟩, ⟨.polynomial 16, [82, 90, 95, 41, 49, 44, 66], ⟨168, true, (141709/1000000)⟩⟩, ⟨.polynomial 56, [85, 0, 20, 42, 83, 76, 43], ⟨568, true, (79471/500000)⟩⟩, ⟨.polynomial 71, [78, 43, 53, 77, 25, 1, 44], ⟨678, true, (55283/500000)⟩⟩, ⟨.polynomial 57, [46, 44, 53, 78, 25, 2, 45], ⟨689, true, (45697/250000)⟩⟩, ⟨.polynomial 58, [10, 9, 89], ⟨24, true, (95703/250000)⟩⟩, ⟨.polynomial 59, [21, 10, 8], ⟨34, true, (96533/250000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (96533/250000)⟩, ⟨24, true, (95703/250000)⟩, ⟨689, true, (45697/250000)⟩, ⟨678, true, (55283/500000)⟩, ⟨568, true, (79471/500000)⟩, ⟨168, true, (141709/1000000)⟩, ⟨257, true, (120819/1000000)⟩, ⟨479, true, (56687/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [22, 96, 47], ⟨38, true, (361969/1000000)⟩⟩, ⟨.polynomial 19, [9, 96, 8], ⟨49, true, (20913/50000)⟩⟩, ⟨.polynomial 22, [8, 19, 82], ⟨125, true, (8551/25000)⟩⟩, ⟨.polynomial 72, [12, 17, 48], ⟨134, true, (54197/125000)⟩⟩, ⟨.polynomial 73, [52, 68, 31], ⟨148, false, (668213/1000000)⟩⟩, ⟨.polynomial 61, [14, 92, 49], ⟨347, true, (178457/500000)⟩⟩, ⟨.polynomial 23, [15, 92, 49], ⟨349, true, (403749/1000000)⟩⟩, ⟨.polynomial 74, [94, 54, 10], ⟨378, true, (82429/250000)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (82429/250000)⟩, ⟨349, true, (403749/1000000)⟩, ⟨347, true, (178457/500000)⟩, ⟨148, false, (668213/1000000)⟩, ⟨134, true, (54197/125000)⟩, ⟨125, true, (8551/25000)⟩, ⟨49, true, (20913/50000)⟩, ⟨38, true, (361969/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [90, 15, 85], ⟨149, true, (149687/500000)⟩⟩, ⟨.polynomial 63, [64, 55], ⟨16, true, (23167/125000)⟩⟩, ⟨.polynomial 75, [2, 64], ⟨358, true, (72653/500000)⟩⟩, ⟨.polynomial 29, [36], ⟨134, false, (335747/500000)⟩⟩, ⟨.polynomial 29, [8], ⟨145, false, (70803/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 104, 24, 25, 12, 105, 102], ⟨368, true, (32313/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 27, 110, 26, 32, 44, 34], ⟨146, true, (220971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [88, 24, 26, 37, 113, 72, 97], ⟨167, true, (103511/1000000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (103511/1000000)⟩, ⟨146, true, (220971/1000000)⟩, ⟨368, true, (32313/250000)⟩, ⟨145, false, (70803/125000)⟩, ⟨134, false, (335747/500000)⟩, ⟨358, true, (72653/500000)⟩, ⟨16, true, (23167/125000)⟩, ⟨149, true, (149687/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [87, 2, 112, 38, 87], ⟨36, false, (340331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 3, 113, 39, 25, 11, 58], ⟨467, true, (21313/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 4, 114, 40, 16, 11, 37], ⟨469, true, (110511/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [88, 99, 117, 119, 35, 103, 39], ⟨478, true, (6607/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [88, 5, 62, 111, 86, 78], ⟨169, false, (513163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [59, 3, 108, 30, 125, 22, 61], ⟨26, true, (154083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [60, 4, 109, 31, 46, 52, 39], ⟨126, true, (17331/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [84, 28, 9, 37, 113, 48, 107], ⟨456, true, (7169/50000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (7169/50000)⟩, ⟨126, true, (17331/100000)⟩, ⟨26, true, (154083/1000000)⟩, ⟨169, false, (513163/1000000)⟩, ⟨478, true, (6607/62500)⟩, ⟨469, true, (110511/500000)⟩, ⟨467, true, (21313/125000)⟩, ⟨36, false, (340331/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨456, true, (7169/50000)⟩, ⟨126, true, (17331/100000)⟩, ⟨26, true, (154083/1000000)⟩, ⟨169, false, (513163/1000000)⟩, ⟨478, true, (6607/62500)⟩, ⟨469, true, (110511/500000)⟩, ⟨467, true, (21313/125000)⟩, ⟨36, false, (340331/1000000)⟩, ⟨167, true, (103511/1000000)⟩, ⟨146, true, (220971/1000000)⟩, ⟨368, true, (32313/250000)⟩, ⟨145, false, (70803/125000)⟩, ⟨134, false, (335747/500000)⟩, ⟨358, true, (72653/500000)⟩, ⟨16, true, (23167/125000)⟩, ⟨149, true, (149687/500000)⟩, ⟨148, false, (668213/1000000)⟩, ⟨134, true, (54197/125000)⟩, ⟨125, true, (8551/25000)⟩, ⟨38, true, (361969/1000000)⟩, ⟨34, true, (96533/250000)⟩, ⟨24, true, (95703/250000)⟩, ⟨689, true, (45697/250000)⟩, ⟨568, true, (79471/500000)⟩, ⟨168, true, (141709/1000000)⟩, ⟨257, true, (120819/1000000)⟩, ⟨479, true, (56687/500000)⟩, ⟨346, true, (25851/250000)⟩, ⟨58, true, (5276/15625)⟩, ⟨46, true, (139909/1000000)⟩, ⟨136, true, (291/2500)⟩, ⟨145, true, (164253/500000)⟩, ⟨124, true, (93339/200000)⟩, ⟨69, true, (179401/500000)⟩, ⟨39, true, (258849/500000)⟩, ⟨25, true, (55967/250000)⟩, ⟨457, true, (71253/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 38, 49, 54, 55, 56, 60, 61, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [40, 22, 66, 10, 19, 34], ⟨36, true, (145763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [12, 61, 63, 37, 22, 36, 84], ⟨27, true, (16207/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 62, 64, 38, 22, 84, 39], ⟨37, true, (168873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [14, 63, 65, 39, 35, 21], ⟨127, true, (8299/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 64, 66, 40, 49, 16], ⟨347, false, (264107/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [16, 65, 67, 41, 75, 48], ⟨357, false, (568397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 66, 68, 42, 23, 74], ⟨137, true, (158153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [18, 67, 69, 43, 46, 23], ⟨478, false, (256489/500000)⟩⟩]
def state23 : List Endpoint := [⟨478, false, (256489/500000)⟩, ⟨137, true, (158153/1000000)⟩, ⟨357, false, (568397/1000000)⟩, ⟨347, false, (264107/500000)⟩, ⟨127, true, (8299/62500)⟩, ⟨37, true, (168873/500000)⟩, ⟨27, true, (16207/100000)⟩, ⟨36, true, (145763/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 65, 34, 70, 37, 22, 41], ⟨67, true, (231/1250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 65, 66, 17, 40, 9, 72], ⟨457, true, (14481/100000)⟩⟩, ⟨.polynomial 32, [12, 39, 81], ⟨24, true, (24187/62500)⟩⟩, ⟨.polynomial 34, [10, 87, 21], ⟨38, true, (73603/200000)⟩⟩, ⟨.polynomial 35, [9, 87, 77], ⟨39, true, (261873/500000)⟩⟩, ⟨.polynomial 64, [4, 88, 69], ⟨69, true, (927/2500)⟩⟩, ⟨.polynomial 36, [85, 15, 23], ⟨124, true, (487281/1000000)⟩⟩, ⟨.polynomial 37, [40, 11, 75], ⟨125, true, (346603/1000000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (346603/1000000)⟩, ⟨124, true, (487281/1000000)⟩, ⟨69, true, (927/2500)⟩, ⟨39, true, (261873/500000)⟩, ⟨38, true, (73603/200000)⟩, ⟨24, true, (24187/62500)⟩, ⟨457, true, (14481/100000)⟩, ⟨67, true, (231/1250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [43, 46, 25], ⟨134, true, (17631/40000)⟩⟩, ⟨.polynomial 38, [44, 84, 23], ⟨347, true, (91727/250000)⟩⟩, ⟨.polynomial 39, [45, 84, 23], ⟨349, true, (208713/500000)⟩⟩, ⟨.polynomial 40, [49, 29, 43], ⟨138, true, (387361/1000000)⟩⟩, ⟨.polynomial 77, [13, 85, 77], ⟨139, true, (344153/1000000)⟩⟩, ⟨.polynomial 42, [11, 83, 81], ⟨145, true, (33081/100000)⟩⟩, ⟨.polynomial 43, [30, 79, 78], ⟨169, true, (289511/1000000)⟩⟩, ⟨.polynomial 65, [107, 3, 60, 95, 74], ⟨123, true, (22031/200000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (22031/200000)⟩, ⟨169, true, (289511/1000000)⟩, ⟨145, true, (33081/100000)⟩, ⟨139, true, (344153/1000000)⟩, ⟨138, true, (387361/1000000)⟩, ⟨349, true, (208713/500000)⟩, ⟨347, true, (91727/250000)⟩, ⟨134, true, (17631/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [108, 91, 21, 97, 31], ⟨237, true, (117707/1000000)⟩⟩, ⟨.polynomial 46, [13, 91, 12, 35, 65], ⟨36, true, (147711/1000000)⟩⟩, ⟨.polynomial 1, [9, 90, 95, 4, 71], ⟨148, true, (19071/125000)⟩⟩, ⟨.polynomial 67, [96, 90, 8, 91, 72], ⟨489, true, (1577/15625)⟩⟩, ⟨.polynomial 48, [65, 6, 109, 11, 71], ⟨14, true, (122803/500000)⟩⟩, ⟨.polynomial 4, [14, 89, 13, 91, 40], ⟨127, true, (136913/1000000)⟩⟩, ⟨.polynomial 5, [13, 90, 98, 92, 41], ⟨137, true, (31867/200000)⟩⟩, ⟨.polynomial 6, [19, 95, 59, 100, 73], ⟨48, true, (8721/62500)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (8721/62500)⟩, ⟨137, true, (31867/200000)⟩, ⟨127, true, (136913/1000000)⟩, ⟨14, true, (122803/500000)⟩, ⟨489, true, (1577/15625)⟩, ⟨148, true, (19071/125000)⟩, ⟨36, true, (147711/1000000)⟩, ⟨237, true, (117707/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [9, 106, 98, 17, 11, 103, 79], ⟨136, true, (118937/1000000)⟩⟩, ⟨.polynomial 78, [6, 106, 13, 104, 102, 34, 45], ⟨268, true, (98781/1000000)⟩⟩, ⟨.polynomial 70, [23, 101, 105, 31, 63, 9, 29], ⟨26, true, (79389/500000)⟩⟩, ⟨.polynomial 50, [96, 22, 111, 16, 3, 101, 75], ⟨46, true, (7283/50000)⟩⟩, ⟨.polynomial 51, [118, 9, 49, 7, 24, 14, 48], ⟨58, true, (354793/1000000)⟩⟩, ⟨.polynomial 54, [121, 98, 109, 1, 25, 108, 91], ⟨346, true, (106271/1000000)⟩⟩, ⟨.polynomial 12, [120, 100, 119, 20, 75, 28, 81], ⟨47, true, (219087/1000000)⟩⟩, ⟨.polynomial 55, [21, 98, 104, 17, 20, 99, 82], ⟨479, true, (118321/1000000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (118321/1000000)⟩, ⟨47, true, (219087/1000000)⟩, ⟨346, true, (106271/1000000)⟩, ⟨58, true, (354793/1000000)⟩, ⟨46, true, (7283/50000)⟩, ⟨26, true, (79389/500000)⟩, ⟨268, true, (98781/1000000)⟩, ⟨136, true, (118937/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨479, true, (118321/1000000)⟩, ⟨47, true, (219087/1000000)⟩, ⟨346, true, (106271/1000000)⟩, ⟨58, true, (354793/1000000)⟩, ⟨46, true, (7283/50000)⟩, ⟨26, true, (79389/500000)⟩, ⟨268, true, (98781/1000000)⟩, ⟨136, true, (118937/1000000)⟩, ⟨48, true, (8721/62500)⟩, ⟨137, true, (31867/200000)⟩, ⟨127, true, (136913/1000000)⟩, ⟨14, true, (122803/500000)⟩, ⟨489, true, (1577/15625)⟩, ⟨148, true, (19071/125000)⟩, ⟨36, true, (147711/1000000)⟩, ⟨123, true, (22031/200000)⟩, ⟨145, true, (33081/100000)⟩, ⟨139, true, (344153/1000000)⟩, ⟨138, true, (387361/1000000)⟩, ⟨349, true, (208713/500000)⟩, ⟨347, true, (91727/250000)⟩, ⟨124, true, (487281/1000000)⟩, ⟨69, true, (927/2500)⟩, ⟨39, true, (261873/500000)⟩, ⟨24, true, (24187/62500)⟩, ⟨457, true, (14481/100000)⟩, ⟨478, false, (256489/500000)⟩, ⟨357, false, (568397/1000000)⟩, ⟨347, false, (264107/500000)⟩, ⟨27, true, (16207/100000)⟩, ⟨126, true, (17331/100000)⟩, ⟨478, true, (6607/62500)⟩, ⟨469, true, (110511/500000)⟩, ⟨467, true, (21313/125000)⟩, ⟨36, false, (340331/1000000)⟩, ⟨146, true, (220971/1000000)⟩, ⟨368, true, (32313/250000)⟩, ⟨134, false, (335747/500000)⟩, ⟨149, true, (149687/500000)⟩, ⟨568, true, (79471/500000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 32, 34, 35, 38, 41, 44, 45, 46, 47, 49, 50, 52, 55, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 13, [24, 63, 21, 83, 86, 25, 53], ⟨257, true, (15733/125000)⟩⟩, ⟨.polynomial 16, [72, 80, 85, 37, 41, 40, 56], ⟨168, true, (4623/31250)⟩⟩, ⟨.polynomial 56, [75, 0, 18, 38, 73, 66, 39], ⟨568, true, (164243/1000000)⟩⟩, ⟨.polynomial 71, [68, 39, 12, 67, 23, 1, 40], ⟨678, true, (120801/1000000)⟩⟩, ⟨.polynomial 57, [42, 40, 21, 68, 23, 2, 41], ⟨689, true, (197251/1000000)⟩⟩, ⟨.polynomial 58, [10, 9, 79], ⟨24, true, (198719/500000)⟩⟩, ⟨.polynomial 59, [20, 10, 8], ⟨34, true, (199821/500000)⟩⟩, ⟨.polynomial 60, [21, 86, 43], ⟨38, true, (369963/1000000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (369963/1000000)⟩, ⟨34, true, (199821/500000)⟩, ⟨24, true, (198719/500000)⟩, ⟨689, true, (197251/1000000)⟩, ⟨678, true, (120801/1000000)⟩, ⟨568, true, (164243/1000000)⟩, ⟨168, true, (4623/31250)⟩, ⟨257, true, (15733/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [9, 86, 8], ⟨49, true, (53801/125000)⟩⟩, ⟨.polynomial 22, [8, 19, 72], ⟨125, true, (355777/1000000)⟩⟩, ⟨.polynomial 72, [12, 17, 45], ⟨134, true, (446179/1000000)⟩⟩, ⟨.polynomial 73, [48, 58, 29], ⟨148, false, (319143/500000)⟩⟩, ⟨.polynomial 61, [14, 82, 45], ⟨347, true, (14791/40000)⟩⟩, ⟨.polynomial 23, [15, 82, 45], ⟨349, true, (420293/1000000)⟩⟩, ⟨.polynomial 74, [84, 50, 10], ⟨378, true, (343053/1000000)⟩⟩, ⟨.polynomial 62, [80, 15, 75], ⟨149, true, (304321/1000000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (304321/1000000)⟩, ⟨378, true, (343053/1000000)⟩, ⟨349, true, (420293/1000000)⟩, ⟨347, true, (14791/40000)⟩, ⟨148, false, (319143/500000)⟩, ⟨134, true, (446179/1000000)⟩, ⟨125, true, (355777/1000000)⟩, ⟨49, true, (53801/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [56, 50], ⟨16, true, (93091/500000)⟩⟩, ⟨.polynomial 75, [2, 44], ⟨358, true, (76223/500000)⟩⟩, ⟨.polynomial 29, [34], ⟨134, false, (66919/100000)⟩⟩, ⟨.polynomial 29, [8], ⟨145, false, (553821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 94, 24, 25, 12, 95, 92], ⟨368, true, (130329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 27, 100, 26, 32, 42, 34], ⟨146, true, (22851/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [78, 24, 26, 36, 103, 31, 87], ⟨167, true, (104693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [77, 2, 102, 37, 77], ⟨36, false, (169627/500000)⟩⟩]
def state30 : List Endpoint := [⟨36, false, (169627/500000)⟩, ⟨167, true, (104693/1000000)⟩, ⟨146, true, (22851/100000)⟩, ⟨368, true, (130329/1000000)⟩, ⟨145, false, (553821/1000000)⟩, ⟨134, false, (66919/100000)⟩, ⟨358, true, (76223/500000)⟩, ⟨16, true, (93091/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 3, 103, 38, 25, 11, 55], ⟨467, true, (43907/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [79, 4, 104, 39, 16, 11, 37], ⟨469, true, (230049/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 89, 107, 109, 34, 93, 39], ⟨478, true, (107951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 5, 57, 101, 76, 68], ⟨169, false, (10261/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [56, 3, 98, 30, 115, 22, 57], ⟨26, true, (160497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 4, 99, 31, 44, 50, 39], ⟨126, true, (181937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [58, 5, 100, 32, 11, 95], ⟨146, false, (15921/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [59, 6, 101, 33, 78, 57], ⟨468, false, (92463/250000)⟩⟩]
def state31 : List Endpoint := [⟨468, false, (92463/250000)⟩, ⟨146, false, (15921/40000)⟩, ⟨126, true, (181937/1000000)⟩, ⟨26, true, (160497/1000000)⟩, ⟨169, false, (10261/20000)⟩, ⟨478, true, (107951/1000000)⟩, ⟨469, true, (230049/1000000)⟩, ⟨467, true, (43907/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨468, false, (92463/250000)⟩, ⟨146, false, (15921/40000)⟩, ⟨126, true, (181937/1000000)⟩, ⟨26, true, (160497/1000000)⟩, ⟨169, false, (10261/20000)⟩, ⟨478, true, (107951/1000000)⟩, ⟨469, true, (230049/1000000)⟩, ⟨467, true, (43907/250000)⟩, ⟨36, false, (169627/500000)⟩, ⟨167, true, (104693/1000000)⟩, ⟨146, true, (22851/100000)⟩, ⟨368, true, (130329/1000000)⟩, ⟨145, false, (553821/1000000)⟩, ⟨134, false, (66919/100000)⟩, ⟨358, true, (76223/500000)⟩, ⟨16, true, (93091/500000)⟩, ⟨149, true, (304321/1000000)⟩, ⟨148, false, (319143/500000)⟩, ⟨134, true, (446179/1000000)⟩, ⟨125, true, (355777/1000000)⟩, ⟨38, true, (369963/1000000)⟩, ⟨34, true, (199821/500000)⟩, ⟨689, true, (197251/1000000)⟩, ⟨568, true, (164243/1000000)⟩, ⟨168, true, (4623/31250)⟩, ⟨257, true, (15733/125000)⟩, ⟨479, true, (118321/1000000)⟩, ⟨346, true, (106271/1000000)⟩, ⟨58, true, (354793/1000000)⟩, ⟨46, true, (7283/50000)⟩, ⟨136, true, (118937/1000000)⟩, ⟨145, true, (33081/100000)⟩, ⟨124, true, (487281/1000000)⟩, ⟨69, true, (927/2500)⟩, ⟨39, true, (261873/500000)⟩, ⟨457, true, (14481/100000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 34, 35, 36, 39, 48, 53, 54, 55, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [40, 24, 11, 30, 69, 31, 63], ⟨456, true, (72229/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [40, 23, 66, 12, 21, 35], ⟨36, true, (148791/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 61, 63, 37, 23, 83, 38], ⟨37, true, (42669/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [15, 62, 64, 38, 35, 22], ⟨127, true, (141569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 63, 65, 39, 48, 17], ⟨347, false, (16357/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [17, 64, 66, 40, 74, 47], ⟨357, false, (280693/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 65, 67, 41, 24, 73], ⟨137, true, (40967/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [19, 66, 68, 42, 45, 24], ⟨478, false, (489569/1000000)⟩⟩]
def state32 : List Endpoint := [⟨478, false, (489569/1000000)⟩, ⟨137, true, (40967/250000)⟩, ⟨357, false, (280693/500000)⟩, ⟨347, false, (16357/31250)⟩, ⟨127, true, (141569/1000000)⟩, ⟨37, true, (42669/125000)⟩, ⟨36, true, (148791/1000000)⟩, ⟨456, true, (72229/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [45, 64, 34, 69, 37, 23, 41], ⟨67, true, (47737/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 64, 65, 18, 40, 8, 71], ⟨457, true, (29087/200000)⟩⟩, ⟨.polynomial 32, [13, 39, 80], ⟨24, true, (399157/1000000)⟩⟩, ⟨.polynomial 34, [9, 86, 22], ⟨38, true, (9303/25000)⟩⟩, ⟨.polynomial 35, [9, 86, 76], ⟨39, true, (65919/125000)⟩⟩, ⟨.polynomial 64, [4, 87, 68], ⟨69, true, (94237/250000)⟩⟩, ⟨.polynomial 36, [84, 16, 24], ⟨124, true, (503447/1000000)⟩⟩, ⟨.polynomial 37, [40, 11, 74], ⟨125, true, (360433/1000000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (360433/1000000)⟩, ⟨124, true, (503447/1000000)⟩, ⟨69, true, (94237/250000)⟩, ⟨39, true, (65919/125000)⟩, ⟨38, true, (9303/25000)⟩, ⟨24, true, (399157/1000000)⟩, ⟨457, true, (29087/200000)⟩, ⟨67, true, (47737/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 76, [43, 46, 26], ⟨134, true, (226859/500000)⟩⟩, ⟨.polynomial 38, [44, 83, 24], ⟨347, true, (374899/1000000)⟩⟩, ⟨.polynomial 39, [45, 83, 24], ⟨349, true, (10733/25000)⟩⟩, ⟨.polynomial 40, [49, 30, 43], ⟨138, true, (198601/500000)⟩⟩, ⟨.polynomial 77, [13, 84, 76], ⟨139, true, (87467/250000)⟩⟩, ⟨.polynomial 42, [11, 82, 80], ⟨145, true, (66287/200000)⟩⟩, ⟨.polynomial 43, [31, 78, 77], ⟨169, true, (290693/1000000)⟩⟩, ⟨.polynomial 65, [106, 3, 59, 94, 73], ⟨123, true, (55891/500000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (55891/500000)⟩, ⟨169, true, (290693/1000000)⟩, ⟨145, true, (66287/200000)⟩, ⟨139, true, (87467/250000)⟩, ⟨138, true, (198601/500000)⟩, ⟨349, true, (10733/25000)⟩, ⟨347, true, (374899/1000000)⟩, ⟨134, true, (226859/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [107, 90, 21, 96, 32], ⟨237, true, (119069/1000000)⟩⟩, ⟨.polynomial 45, [108, 90, 12, 97, 33], ⟨239, true, (170057/1000000)⟩⟩, ⟨.polynomial 46, [14, 91, 13, 37, 65], ⟨36, true, (74881/500000)⟩⟩, ⟨.polynomial 1, [10, 90, 95, 5, 71], ⟨148, true, (155251/1000000)⟩⟩, ⟨.polynomial 67, [96, 90, 9, 91, 72], ⟨489, true, (1291/12500)⟩⟩, ⟨.polynomial 48, [65, 7, 109, 12, 71], ⟨14, true, (62481/250000)⟩⟩, ⟨.polynomial 4, [15, 89, 14, 91, 42], ⟨127, true, (72533/500000)⟩⟩, ⟨.polynomial 5, [14, 90, 98, 92, 43], ⟨137, true, (82567/500000)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (82567/500000)⟩, ⟨127, true, (72533/500000)⟩, ⟨14, true, (62481/250000)⟩, ⟨489, true, (1291/12500)⟩, ⟨148, true, (155251/1000000)⟩, ⟨36, true, (74881/500000)⟩, ⟨239, true, (170057/1000000)⟩, ⟨237, true, (119069/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 6, [20, 95, 60, 100, 73], ⟨48, true, (28747/200000)⟩⟩, ⟨.polynomial 11, [10, 106, 98, 18, 12, 103, 79], ⟨136, true, (15173/125000)⟩⟩, ⟨.polynomial 78, [6, 106, 14, 104, 102, 36, 47], ⟨268, true, (102061/1000000)⟩⟩, ⟨.polynomial 70, [24, 101, 105, 32, 64, 10, 30], ⟨26, true, (32941/200000)⟩⟩, ⟨.polynomial 50, [96, 23, 111, 17, 3, 101, 75], ⟨46, true, (29663/200000)⟩⟩, ⟨.polynomial 51, [118, 9, 51, 7, 25, 15, 50], ⟨58, true, (364119/1000000)⟩⟩, ⟨.polynomial 79, [110, 99, 104, 23, 13, 48, 51], ⟨267, true, (123549/1000000)⟩⟩, ⟨.polynomial 80, [111, 55, 104, 24, 13, 49, 52], ⟨269, true, (21291/125000)⟩⟩]
def state36 : List Endpoint := [⟨269, true, (21291/125000)⟩, ⟨267, true, (123549/1000000)⟩, ⟨58, true, (364119/1000000)⟩, ⟨46, true, (29663/200000)⟩, ⟨26, true, (32941/200000)⟩, ⟨268, true, (102061/1000000)⟩, ⟨136, true, (15173/125000)⟩, ⟨48, true, (28747/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨269, true, (21291/125000)⟩, ⟨267, true, (123549/1000000)⟩, ⟨58, true, (364119/1000000)⟩, ⟨46, true, (29663/200000)⟩, ⟨26, true, (32941/200000)⟩, ⟨268, true, (102061/1000000)⟩, ⟨136, true, (15173/125000)⟩, ⟨48, true, (28747/200000)⟩, ⟨137, true, (82567/500000)⟩, ⟨127, true, (72533/500000)⟩, ⟨14, true, (62481/250000)⟩, ⟨489, true, (1291/12500)⟩, ⟨148, true, (155251/1000000)⟩, ⟨36, true, (74881/500000)⟩, ⟨123, true, (55891/500000)⟩, ⟨145, true, (66287/200000)⟩, ⟨139, true, (87467/250000)⟩, ⟨349, true, (10733/25000)⟩, ⟨347, true, (374899/1000000)⟩, ⟨124, true, (503447/1000000)⟩, ⟨69, true, (94237/250000)⟩, ⟨39, true, (65919/125000)⟩, ⟨38, true, (9303/25000)⟩, ⟨24, true, (399157/1000000)⟩, ⟨457, true, (29087/200000)⟩, ⟨478, false, (489569/1000000)⟩, ⟨357, false, (280693/500000)⟩, ⟨347, false, (16357/31250)⟩, ⟨468, false, (92463/250000)⟩, ⟨146, false, (15921/40000)⟩, ⟨126, true, (181937/1000000)⟩, ⟨478, true, (107951/1000000)⟩, ⟨469, true, (230049/1000000)⟩, ⟨467, true, (43907/250000)⟩, ⟨36, false, (169627/500000)⟩, ⟨146, true, (22851/100000)⟩, ⟨368, true, (130329/1000000)⟩, ⟨134, false, (66919/100000)⟩, ⟨149, true, (304321/1000000)⟩, ⟨568, true, (164243/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 21, 22, 25, 26, 27, 28, 29, 30, 32, 34, 35, 40, 41, 42, 45, 46, 47, 48, 50, 51, 53, 56, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [87, 64, 75, 3, 22, 74, 57], ⟨346, true, (21491/200000)⟩⟩, ⟨.polynomial 12, [86, 66, 85, 19, 41, 25, 47], ⟨47, true, (221829/1000000)⟩⟩, ⟨.polynomial 55, [20, 64, 70, 17, 19, 65, 48], ⟨479, true, (60249/500000)⟩⟩, ⟨.polynomial 13, [26, 66, 22, 86, 89, 27, 56], ⟨257, true, (129441/1000000)⟩⟩, ⟨.polynomial 16, [75, 83, 88, 40, 44, 43, 59], ⟨168, true, (74983/500000)⟩⟩, ⟨.polynomial 56, [78, 0, 20, 41, 76, 69, 42], ⟨568, true, (165837/1000000)⟩⟩, ⟨.polynomial 71, [71, 42, 14, 70, 24, 1, 43], ⟨678, true, (31269/250000)⟩⟩, ⟨.polynomial 57, [45, 43, 23, 71, 24, 2, 44], ⟨689, true, (204101/1000000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (204101/1000000)⟩, ⟨678, true, (31269/250000)⟩, ⟨568, true, (165837/1000000)⟩, ⟨168, true, (74983/500000)⟩, ⟨257, true, (129441/1000000)⟩, ⟨479, true, (60249/500000)⟩, ⟨47, true, (221829/1000000)⟩, ⟨346, true, (21491/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 58, [12, 11, 82], ⟨24, true, (20301/50000)⟩⟩, ⟨.polynomial 59, [22, 12, 8], ⟨34, true, (101383/250000)⟩⟩, ⟨.polynomial 60, [23, 89, 46], ⟨38, true, (373091/1000000)⟩⟩, ⟨.polynomial 19, [9, 89, 8], ⟨49, true, (435327/1000000)⟩⟩, ⟨.polynomial 81, [86, 13, 45], ⟨247, true, (392177/1000000)⟩⟩, ⟨.polynomial 82, [87, 13, 45], ⟨249, true, (493377/1000000)⟩⟩, ⟨.polynomial 22, [10, 23, 77], ⟨125, true, (367507/1000000)⟩⟩, ⟨.polynomial 72, [14, 21, 50], ⟨134, true, (457349/1000000)⟩⟩]
def state38 : List Endpoint := [⟨134, true, (457349/1000000)⟩, ⟨125, true, (367507/1000000)⟩, ⟨249, true, (493377/1000000)⟩, ⟨247, true, (392177/1000000)⟩, ⟨49, true, (435327/1000000)⟩, ⟨38, true, (373091/1000000)⟩, ⟨34, true, (101383/250000)⟩, ⟨24, true, (20301/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 74, [86, 52, 9], ⟨378, true, (69681/200000)⟩⟩, ⟨.polynomial 83, [46, 45, 12], ⟨148, false, (617911/1000000)⟩⟩, ⟨.polynomial 62, [83, 15, 78], ⟨149, true, (153249/500000)⟩⟩, ⟨.polynomial 63, [59, 53], ⟨16, true, (46619/250000)⟩⟩, ⟨.polynomial 75, [3, 46], ⟨358, true, (39303/250000)⟩⟩, ⟨.polynomial 29, [36], ⟨134, false, (133713/200000)⟩⟩, ⟨.polynomial 29, [6], ⟨145, false, (542651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 97, 26, 27, 12, 98, 95], ⟨368, true, (130751/1000000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (130751/1000000)⟩, ⟨145, false, (542651/1000000)⟩, ⟨134, false, (133713/200000)⟩, ⟨358, true, (39303/250000)⟩, ⟨16, true, (46619/250000)⟩, ⟨149, true, (153249/500000)⟩, ⟨148, false, (617911/1000000)⟩, ⟨378, true, (69681/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 29, 103, 28, 34, 43, 36], ⟨146, true, (58611/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 30, 104, 29, 23, 12, 56], ⟨467, true, (17963/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 31, 105, 30, 14, 12, 37], ⟨469, true, (47089/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 26, 30, 40, 108, 35, 92], ⟨167, true, (105947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [82, 4, 107, 41, 82], ⟨36, false, (21177/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [81, 92, 110, 112, 36, 96, 41], ⟨478, true, (108921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [81, 5, 60, 104, 79, 71], ⟨169, false, (512977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [58, 5, 101, 30, 45, 50, 40], ⟨126, true, (47051/250000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (47051/250000)⟩, ⟨169, false, (512977/1000000)⟩, ⟨478, true, (108921/1000000)⟩, ⟨36, false, (21177/62500)⟩, ⟨167, true, (105947/1000000)⟩, ⟨469, true, (47089/200000)⟩, ⟨467, true, (17963/100000)⟩, ⟨146, true, (58611/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨126, true, (47051/250000)⟩, ⟨169, false, (512977/1000000)⟩, ⟨478, true, (108921/1000000)⟩, ⟨36, false, (21177/62500)⟩, ⟨167, true, (105947/1000000)⟩, ⟨469, true, (47089/200000)⟩, ⟨467, true, (17963/100000)⟩, ⟨146, true, (58611/250000)⟩, ⟨368, true, (130751/1000000)⟩, ⟨145, false, (542651/1000000)⟩, ⟨134, false, (133713/200000)⟩, ⟨358, true, (39303/250000)⟩, ⟨16, true, (46619/250000)⟩, ⟨149, true, (153249/500000)⟩, ⟨148, false, (617911/1000000)⟩, ⟨134, true, (457349/1000000)⟩, ⟨125, true, (367507/1000000)⟩, ⟨38, true, (373091/1000000)⟩, ⟨34, true, (101383/250000)⟩, ⟨24, true, (20301/50000)⟩, ⟨689, true, (204101/1000000)⟩, ⟨678, true, (31269/250000)⟩, ⟨568, true, (165837/1000000)⟩, ⟨168, true, (74983/500000)⟩, ⟨257, true, (129441/1000000)⟩, ⟨479, true, (60249/500000)⟩, ⟨346, true, (21491/200000)⟩, ⟨58, true, (364119/1000000)⟩, ⟨46, true, (29663/200000)⟩, ⟨136, true, (15173/125000)⟩, ⟨145, true, (66287/200000)⟩, ⟨124, true, (503447/1000000)⟩, ⟨69, true, (94237/250000)⟩, ⟨39, true, (65919/125000)⟩, ⟨457, true, (29087/200000)⟩, ⟨478, false, (489569/1000000)⟩, ⟨347, false, (16357/31250)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 34, 35, 38, 47, 51, 52, 53, 56, 57, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [36, 6, 66, 26, 10, 61], ⟨146, false, (196717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [37, 7, 67, 27, 45, 36], ⟨468, false, (22257/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [43, 25, 10, 31, 71, 32, 65], ⟨456, true, (36203/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [43, 23, 68, 11, 20, 36], ⟨36, true, (18777/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 63, 65, 38, 22, 85, 41], ⟨37, true, (68729/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [14, 64, 66, 39, 36, 21], ⟨127, true, (9329/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 65, 67, 40, 51, 16], ⟨347, false, (130003/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [16, 66, 68, 41, 76, 50], ⟨357, false, (554899/1000000)⟩⟩]
def state41 : List Endpoint := [⟨357, false, (554899/1000000)⟩, ⟨347, false, (130003/250000)⟩, ⟨127, true, (9329/62500)⟩, ⟨37, true, (68729/200000)⟩, ⟨36, true, (18777/125000)⟩, ⟨456, true, (36203/250000)⟩, ⟨468, false, (22257/62500)⟩, ⟨146, false, (196717/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 67, 69, 42, 23, 75], ⟨137, true, (42289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [18, 68, 70, 43, 48, 23], ⟨478, false, (473117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 66, 35, 71, 38, 22, 42], ⟨67, true, (193829/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 66, 67, 15, 41, 8, 73], ⟨457, true, (7281/50000)⟩⟩, ⟨.polynomial 34, [8, 87, 20], ⟨38, true, (373967/1000000)⟩⟩, ⟨.polynomial 35, [8, 87, 77], ⟨39, true, (105929/200000)⟩⟩, ⟨.polynomial 64, [3, 88, 69], ⟨69, true, (379829/1000000)⟩⟩, ⟨.polynomial 36, [85, 15, 22], ⟨124, true, (8057/15625)⟩⟩]
def state42 : List Endpoint := [⟨124, true, (8057/15625)⟩, ⟨69, true, (379829/1000000)⟩, ⟨39, true, (105929/200000)⟩, ⟨38, true, (373967/1000000)⟩, ⟨457, true, (7281/50000)⟩, ⟨67, true, (193829/1000000)⟩, ⟨478, false, (473117/1000000)⟩, ⟨137, true, (42289/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [40, 10, 75], ⟨125, true, (74341/200000)⟩⟩, ⟨.polynomial 76, [43, 46, 24], ⟨134, true, (463283/1000000)⟩⟩, ⟨.polynomial 38, [44, 84, 24], ⟨347, true, (76017/200000)⟩⟩, ⟨.polynomial 39, [45, 84, 24], ⟨349, true, (4359/10000)⟩⟩, ⟨.polynomial 40, [49, 28, 43], ⟨138, true, (402101/1000000)⟩⟩, ⟨.polynomial 77, [12, 85, 77], ⟨139, true, (88789/250000)⟩⟩, ⟨.polynomial 41, [88, 30, 43], ⟨378, true, (348827/1000000)⟩⟩, ⟨.polynomial 42, [11, 84, 82], ⟨145, true, (16581/50000)⟩⟩]
def state43 : List Endpoint := [⟨145, true, (16581/50000)⟩, ⟨378, true, (348827/1000000)⟩, ⟨139, true, (88789/250000)⟩, ⟨138, true, (402101/1000000)⟩, ⟨349, true, (4359/10000)⟩, ⟨347, true, (76017/200000)⟩, ⟨134, true, (463283/1000000)⟩, ⟨125, true, (74341/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [28, 80, 79], ⟨169, true, (291947/1000000)⟩⟩, ⟨.polynomial 65, [108, 4, 62, 96, 76], ⟨123, true, (7037/62500)⟩⟩, ⟨.polynomial 66, [109, 92, 21, 98, 29], ⟨237, true, (59923/500000)⟩⟩, ⟨.polynomial 45, [110, 92, 13, 99, 30], ⟨239, true, (85449/500000)⟩⟩, ⟨.polynomial 46, [15, 93, 14, 36, 68], ⟨36, true, (9423/62500)⟩⟩, ⟨.polynomial 1, [11, 92, 97, 5, 74], ⟨148, true, (157179/1000000)⟩⟩, ⟨.polynomial 67, [98, 92, 10, 93, 75], ⟨489, true, (104581/1000000)⟩⟩, ⟨.polynomial 48, [68, 7, 111, 13, 74], ⟨14, true, (63257/250000)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (63257/250000)⟩, ⟨489, true, (104581/1000000)⟩, ⟨148, true, (157179/1000000)⟩, ⟨36, true, (9423/62500)⟩, ⟨239, true, (85449/500000)⟩, ⟨237, true, (59923/500000)⟩, ⟨123, true, (7037/62500)⟩, ⟨169, true, (291947/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 4, [16, 91, 15, 93, 41], ⟨127, true, (6083/40000)⟩⟩, ⟨.polynomial 5, [15, 92, 100, 94, 42], ⟨137, true, (170173/1000000)⟩⟩, ⟨.polynomial 84, [0, 36, 11, 95, 27], ⟨178, true, (98029/1000000)⟩⟩, ⟨.polynomial 6, [22, 98, 62, 103, 77], ⟨48, true, (18243/125000)⟩⟩, ⟨.polynomial 11, [11, 109, 101, 20, 14, 106, 83], ⟨136, true, (123373/1000000)⟩⟩, ⟨.polynomial 78, [7, 109, 16, 107, 105, 37, 47], ⟨268, true, (103977/1000000)⟩⟩, ⟨.polynomial 70, [57, 104, 108, 33, 66, 11, 31], ⟨26, true, (168253/1000000)⟩⟩, ⟨.polynomial 50, [99, 25, 114, 19, 3, 104, 79], ⟨46, true, (149809/1000000)⟩⟩]
def state45 : List Endpoint := [⟨46, true, (149809/1000000)⟩, ⟨26, true, (168253/1000000)⟩, ⟨268, true, (103977/1000000)⟩, ⟨136, true, (123373/1000000)⟩, ⟨48, true, (18243/125000)⟩, ⟨178, true, (98029/1000000)⟩, ⟨137, true, (170173/1000000)⟩, ⟨127, true, (6083/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨46, true, (149809/1000000)⟩, ⟨26, true, (168253/1000000)⟩, ⟨268, true, (103977/1000000)⟩, ⟨136, true, (123373/1000000)⟩, ⟨48, true, (18243/125000)⟩, ⟨178, true, (98029/1000000)⟩, ⟨137, true, (170173/1000000)⟩, ⟨127, true, (6083/40000)⟩, ⟨14, true, (63257/250000)⟩, ⟨489, true, (104581/1000000)⟩, ⟨148, true, (157179/1000000)⟩, ⟨36, true, (9423/62500)⟩, ⟨239, true, (85449/500000)⟩, ⟨237, true, (59923/500000)⟩, ⟨123, true, (7037/62500)⟩, ⟨145, true, (16581/50000)⟩, ⟨139, true, (88789/250000)⟩, ⟨349, true, (4359/10000)⟩, ⟨347, true, (76017/200000)⟩, ⟨124, true, (8057/15625)⟩, ⟨69, true, (379829/1000000)⟩, ⟨39, true, (105929/200000)⟩, ⟨38, true, (373967/1000000)⟩, ⟨457, true, (7281/50000)⟩, ⟨478, false, (473117/1000000)⟩, ⟨357, false, (554899/1000000)⟩, ⟨347, false, (130003/250000)⟩, ⟨468, false, (22257/62500)⟩, ⟨146, false, (196717/500000)⟩, ⟨126, true, (47051/250000)⟩, ⟨478, true, (108921/1000000)⟩, ⟨469, true, (47089/200000)⟩, ⟨467, true, (17963/100000)⟩, ⟨146, true, (58611/250000)⟩, ⟨368, true, (130751/1000000)⟩, ⟨134, false, (133713/200000)⟩, ⟨358, true, (39303/250000)⟩, ⟨149, true, (153249/500000)⟩, ⟨24, true, (20301/50000)⟩, ⟨568, true, (165837/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 24, 25, 26, 27, 28, 30, 32, 33, 38, 39, 40, 42, 45, 46, 47, 48, 50, 51, 53, 59, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [84, 10, 36, 8, 22, 15, 35], ⟨58, true, (184759/500000)⟩⟩, ⟨.polynomial 79, [76, 65, 70, 20, 14, 34, 36], ⟨267, true, (126691/1000000)⟩⟩, ⟨.polynomial 80, [77, 39, 70, 21, 14, 35, 37], ⟨269, true, (43573/250000)⟩⟩, ⟨.polynomial 54, [89, 66, 77, 3, 25, 76, 59], ⟨346, true, (108041/1000000)⟩⟩, ⟨.polynomial 12, [88, 68, 87, 22, 44, 27, 50], ⟨47, true, (223539/1000000)⟩⟩, ⟨.polynomial 55, [23, 66, 72, 20, 22, 67, 51], ⟨479, true, (60883/500000)⟩⟩, ⟨.polynomial 13, [44, 68, 25, 88, 91, 29, 59], ⟨257, true, (65909/500000)⟩⟩, ⟨.polynomial 16, [77, 85, 90, 41, 47, 46, 62], ⟨168, true, (9413/62500)⟩⟩]
def state46 : List Endpoint := [⟨168, true, (9413/62500)⟩, ⟨257, true, (65909/500000)⟩, ⟨479, true, (60883/500000)⟩, ⟨47, true, (223539/1000000)⟩, ⟨346, true, (108041/1000000)⟩, ⟨269, true, (43573/250000)⟩, ⟨267, true, (126691/1000000)⟩, ⟨58, true, (184759/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [80, 0, 23, 42, 78, 71, 43], ⟨568, true, (41589/250000)⟩⟩, ⟨.polynomial 71, [73, 43, 15, 72, 27, 1, 44], ⟨678, true, (127481/1000000)⟩⟩, ⟨.polynomial 57, [47, 44, 26, 73, 27, 2, 45], ⟨689, true, (10377/50000)⟩⟩, ⟨.polynomial 58, [12, 11, 84], ⟨24, true, (205531/500000)⟩⟩, ⟨.polynomial 59, [23, 12, 8], ⟨34, true, (204309/500000)⟩⟩, ⟨.polynomial 60, [24, 91, 47], ⟨38, true, (374519/1000000)⟩⟩, ⟨.polynomial 19, [9, 91, 8], ⟨49, true, (87661/200000)⟩⟩, ⟨.polynomial 81, [88, 13, 47], ⟨247, true, (399321/1000000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (399321/1000000)⟩, ⟨49, true, (87661/200000)⟩, ⟨38, true, (374519/1000000)⟩, ⟨34, true, (204309/500000)⟩, ⟨24, true, (205531/500000)⟩, ⟨689, true, (10377/50000)⟩, ⟨678, true, (127481/1000000)⟩, ⟨568, true, (41589/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 82, [89, 13, 47], ⟨249, true, (502737/1000000)⟩⟩, ⟨.polynomial 22, [10, 24, 79], ⟨125, true, (376893/1000000)⟩⟩, ⟨.polynomial 72, [14, 21, 51], ⟨134, true, (232929/500000)⟩⟩, ⟨.polynomial 74, [88, 53, 9], ⟨378, true, (5488/15625)⟩⟩, ⟨.polynomial 83, [48, 47, 12], ⟨148, false, (299469/500000)⟩⟩, ⟨.polynomial 62, [85, 15, 80], ⟨149, true, (153883/500000)⟩⟩, ⟨.polynomial 75, [2, 47], ⟨358, true, (32143/200000)⟩⟩, ⟨.polynomial 29, [38], ⟨134, false, (33419/50000)⟩⟩]
def state48 : List Endpoint := [⟨134, false, (33419/50000)⟩, ⟨358, true, (32143/200000)⟩, ⟨149, true, (153883/500000)⟩, ⟨148, false, (299469/500000)⟩, ⟨378, true, (5488/15625)⟩, ⟨134, true, (232929/500000)⟩, ⟨125, true, (376893/1000000)⟩, ⟨249, true, (502737/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [5], ⟨145, false, (267071/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 98, 25, 26, 11, 99, 96], ⟨368, true, (130943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [82, 28, 104, 27, 112, 80], ⟨36, false, (84391/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 29, 105, 28, 35, 46, 37], ⟨146, true, (238743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 30, 106, 29, 23, 12, 58], ⟨467, true, (91119/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [85, 31, 107, 30, 14, 12, 38], ⟨469, true, (59921/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [84, 4, 108, 41, 110, 36, 35], ⟨167, true, (21421/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [83, 93, 111, 113, 35, 97, 41], ⟨478, true, (109503/1000000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (109503/1000000)⟩, ⟨167, true, (21421/200000)⟩, ⟨469, true, (59921/250000)⟩, ⟨467, true, (91119/500000)⟩, ⟨146, true, (238743/1000000)⟩, ⟨36, false, (84391/250000)⟩, ⟨368, true, (130943/1000000)⟩, ⟨145, false, (267071/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨478, true, (109503/1000000)⟩, ⟨167, true, (21421/200000)⟩, ⟨469, true, (59921/250000)⟩, ⟨467, true, (91119/500000)⟩, ⟨146, true, (238743/1000000)⟩, ⟨36, false, (84391/250000)⟩, ⟨368, true, (130943/1000000)⟩, ⟨145, false, (267071/500000)⟩, ⟨134, false, (33419/50000)⟩, ⟨358, true, (32143/200000)⟩, ⟨149, true, (153883/500000)⟩, ⟨148, false, (299469/500000)⟩, ⟨134, true, (232929/500000)⟩, ⟨125, true, (376893/1000000)⟩, ⟨38, true, (374519/1000000)⟩, ⟨34, true, (204309/500000)⟩, ⟨24, true, (205531/500000)⟩, ⟨689, true, (10377/50000)⟩, ⟨678, true, (127481/1000000)⟩, ⟨568, true, (41589/250000)⟩, ⟨168, true, (9413/62500)⟩, ⟨257, true, (65909/500000)⟩, ⟨479, true, (60883/500000)⟩, ⟨346, true, (108041/1000000)⟩, ⟨267, true, (126691/1000000)⟩, ⟨58, true, (184759/500000)⟩, ⟨46, true, (149809/1000000)⟩, ⟨136, true, (123373/1000000)⟩, ⟨127, true, (6083/40000)⟩, ⟨14, true, (63257/250000)⟩, ⟨123, true, (7037/62500)⟩, ⟨145, true, (16581/50000)⟩, ⟨124, true, (8057/15625)⟩, ⟨69, true, (379829/1000000)⟩, ⟨39, true, (105929/200000)⟩, ⟨457, true, (7281/50000)⟩, ⟨478, false, (473117/1000000)⟩, ⟨347, false, (130003/250000)⟩, ⟨126, true, (47051/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 39, 40, 46, 47, 51, 52, 53, 55, 56, 58, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [50, 4, 38, 72, 48, 40], ⟨169, false, (20517/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 4, 69, 24, 40, 30, 80], ⟨16, true, (186803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [39, 5, 70, 25, 32, 34, 30], ⟨126, true, (96439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [40, 6, 71, 26, 11, 66], ⟨146, false, (390657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [41, 7, 72, 27, 50, 40], ⟨468, false, (346813/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [48, 25, 11, 32, 76, 36, 70], ⟨456, true, (72471/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [48, 23, 73, 12, 20, 40], ⟨36, true, (15099/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 68, 70, 42, 22, 90, 46], ⟨37, true, (86303/250000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (86303/250000)⟩, ⟨36, true, (15099/100000)⟩, ⟨456, true, (72471/500000)⟩, ⟨468, false, (346813/1000000)⟩, ⟨146, false, (390657/1000000)⟩, ⟨126, true, (96439/500000)⟩, ⟨16, true, (186803/1000000)⟩, ⟨169, false, (20517/40000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [15, 69, 71, 43, 40, 21], ⟨127, true, (155401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 70, 72, 44, 56, 17], ⟨347, false, (20701/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [17, 71, 73, 45, 81, 55], ⟨357, false, (34361/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 72, 74, 46, 23, 80], ⟨137, true, (43333/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [19, 73, 75, 47, 53, 23], ⟨478, false, (114611/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 71, 35, 76, 39, 11, 46], ⟨67, true, (39077/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 71, 72, 15, 45, 8, 78], ⟨457, true, (72841/500000)⟩⟩, ⟨.polynomial 34, [8, 92, 21], ⟨38, true, (374933/1000000)⟩⟩]
def state51 : List Endpoint := [⟨38, true, (374933/1000000)⟩, ⟨457, true, (72841/500000)⟩, ⟨67, true, (39077/200000)⟩, ⟨478, false, (114611/250000)⟩, ⟨137, true, (43333/250000)⟩, ⟨357, false, (34361/62500)⟩, ⟨347, false, (20701/40000)⟩, ⟨127, true, (155401/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [8, 92, 82], ⟨39, true, (132803/250000)⟩⟩, ⟨.polynomial 64, [3, 93, 74], ⟨69, true, (76277/200000)⟩⟩, ⟨.polynomial 36, [90, 15, 22], ⟨124, true, (524621/1000000)⟩⟩, ⟨.polynomial 37, [40, 10, 80], ⟨125, true, (380219/1000000)⟩⟩, ⟨.polynomial 76, [43, 47, 24], ⟨134, true, (470157/1000000)⟩⟩, ⟨.polynomial 38, [44, 89, 24], ⟨347, true, (383279/1000000)⟩⟩, ⟨.polynomial 39, [45, 89, 24], ⟨349, true, (17629/40000)⟩⟩, ⟨.polynomial 40, [50, 29, 43], ⟨138, true, (101231/250000)⟩⟩]
def state52 : List Endpoint := [⟨138, true, (101231/250000)⟩, ⟨349, true, (17629/40000)⟩, ⟨347, true, (383279/1000000)⟩, ⟨134, true, (470157/1000000)⟩, ⟨125, true, (380219/1000000)⟩, ⟨124, true, (524621/1000000)⟩, ⟨69, true, (76277/200000)⟩, ⟨39, true, (132803/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 77, [12, 90, 82], ⟨139, true, (89833/250000)⟩⟩, ⟨.polynomial 41, [93, 31, 43], ⟨378, true, (5491/15625)⟩⟩, ⟨.polynomial 42, [11, 89, 87], ⟨145, true, (165841/500000)⟩⟩, ⟨.polynomial 43, [28, 85, 84], ⟨169, true, (58621/200000)⟩⟩, ⟨.polynomial 65, [113, 4, 67, 101, 81], ⟨123, true, (56529/500000)⟩⟩, ⟨.polynomial 66, [114, 97, 21, 103, 34], ⟨237, true, (15091/125000)⟩⟩, ⟨.polynomial 45, [115, 97, 13, 104, 35], ⟨239, true, (42993/250000)⟩⟩, ⟨.polynomial 46, [15, 98, 14, 37, 73], ⟨36, true, (151343/1000000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (151343/1000000)⟩, ⟨239, true, (42993/250000)⟩, ⟨237, true, (15091/125000)⟩, ⟨123, true, (56529/500000)⟩, ⟨169, true, (58621/200000)⟩, ⟨145, true, (165841/500000)⟩, ⟨378, true, (5491/15625)⟩, ⟨139, true, (89833/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨36, true, (151343/1000000)⟩, ⟨239, true, (42993/250000)⟩, ⟨237, true, (15091/125000)⟩, ⟨123, true, (56529/500000)⟩, ⟨169, true, (58621/200000)⟩, ⟨145, true, (165841/500000)⟩, ⟨378, true, (5491/15625)⟩, ⟨139, true, (89833/250000)⟩, ⟨349, true, (17629/40000)⟩, ⟨347, true, (383279/1000000)⟩, ⟨134, true, (470157/1000000)⟩, ⟨125, true, (380219/1000000)⟩, ⟨124, true, (524621/1000000)⟩, ⟨69, true, (76277/200000)⟩, ⟨39, true, (132803/250000)⟩, ⟨38, true, (374933/1000000)⟩, ⟨457, true, (72841/500000)⟩, ⟨478, false, (114611/250000)⟩, ⟨357, false, (34361/62500)⟩, ⟨347, false, (20701/40000)⟩, ⟨37, true, (86303/250000)⟩, ⟨468, false, (346813/1000000)⟩, ⟨146, false, (390657/1000000)⟩, ⟨126, true, (96439/500000)⟩, ⟨478, true, (109503/1000000)⟩, ⟨469, true, (59921/250000)⟩, ⟨467, true, (91119/500000)⟩, ⟨146, true, (238743/1000000)⟩, ⟨368, true, (130943/1000000)⟩, ⟨145, false, (267071/500000)⟩, ⟨134, false, (33419/50000)⟩, ⟨358, true, (32143/200000)⟩, ⟨149, true, (153883/500000)⟩, ⟨148, false, (299469/500000)⟩, ⟨24, true, (205531/500000)⟩, ⟨568, true, (41589/250000)⟩, ⟨267, true, (126691/1000000)⟩, ⟨58, true, (184759/500000)⟩, ⟨46, true, (149809/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 27, 28, 29, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 48, 51, 56, 57, 58, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 1, [10, 64, 69, 5, 33], ⟨345, true, (24901/200000)⟩⟩, ⟨.polynomial 1, [11, 65, 70, 6, 47], ⟨148, true, (3171/20000)⟩⟩, ⟨.polynomial 67, [71, 65, 10, 66, 48], ⟨489, true, (21107/200000)⟩⟩, ⟨.polynomial 48, [42, 8, 82, 13, 47], ⟨14, true, (63809/250000)⟩⟩, ⟨.polynomial 85, [0, 64, 83, 66, 33], ⟨17, true, (11627/125000)⟩⟩, ⟨.polynomial 4, [17, 65, 16, 67, 34], ⟨127, true, (78771/500000)⟩⟩, ⟨.polynomial 5, [16, 66, 74, 68, 35], ⟨137, true, (174081/1000000)⟩⟩, ⟨.polynomial 84, [0, 31, 13, 69, 26], ⟨178, true, (19997/200000)⟩⟩]
def state54 : List Endpoint := [⟨178, true, (19997/200000)⟩, ⟨137, true, (174081/1000000)⟩, ⟨127, true, (78771/500000)⟩, ⟨17, true, (11627/125000)⟩, ⟨14, true, (63809/250000)⟩, ⟨489, true, (21107/200000)⟩, ⟨148, true, (3171/20000)⟩, ⟨345, true, (24901/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 6, [23, 72, 45, 77, 51], ⟨48, true, (147203/1000000)⟩⟩, ⟨.polynomial 11, [13, 82, 75, 21, 16, 79, 57], ⟨136, true, (124891/1000000)⟩⟩, ⟨.polynomial 69, [34, 82, 16, 80, 79, 46, 29], ⟨268, true, (21119/200000)⟩⟩, ⟨.polynomial 70, [45, 78, 81, 31, 49, 13, 30], ⟨26, true, (3417/20000)⟩⟩, ⟨.polynomial 50, [73, 26, 87, 20, 3, 78, 53], ⟨46, true, (3771/25000)⟩⟩, ⟨.polynomial 51, [93, 11, 44, 9, 28, 18, 43], ⟨58, true, (186539/500000)⟩⟩, ⟨.polynomial 79, [86, 76, 81, 26, 16, 41, 44], ⟨267, true, (6453/50000)⟩⟩, ⟨.polynomial 80, [87, 47, 81, 27, 16, 42, 45], ⟨269, true, (5539/31250)⟩⟩]
def state55 : List Endpoint := [⟨269, true, (5539/31250)⟩, ⟨267, true, (6453/50000)⟩, ⟨58, true, (186539/500000)⟩, ⟨46, true, (3771/25000)⟩, ⟨26, true, (3417/20000)⟩, ⟨268, true, (21119/200000)⟩, ⟨136, true, (124891/1000000)⟩, ⟨48, true, (147203/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [98, 77, 87, 3, 31, 86, 70], ⟨346, true, (10839/100000)⟩⟩, ⟨.polynomial 12, [97, 79, 96, 26, 56, 33, 61], ⟨47, true, (3509/15625)⟩⟩, ⟨.polynomial 55, [27, 77, 83, 23, 26, 78, 62], ⟨479, true, (122623/1000000)⟩⟩, ⟨.polynomial 13, [53, 79, 31, 97, 100, 35, 70], ⟨257, true, (133557/1000000)⟩⟩, ⟨.polynomial 16, [88, 95, 99, 48, 59, 55, 73], ⟨168, true, (75417/500000)⟩⟩, ⟨.polynomial 56, [20, 0, 26, 49, 89, 82, 51], ⟨568, true, (166777/1000000)⟩⟩, ⟨.polynomial 71, [84, 50, 15, 83, 31, 1, 52], ⟨678, true, (16117/125000)⟩⟩, ⟨.polynomial 57, [55, 51, 30, 84, 31, 2, 53], ⟨689, true, (209751/1000000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (209751/1000000)⟩, ⟨678, true, (16117/125000)⟩, ⟨568, true, (166777/1000000)⟩, ⟨168, true, (75417/500000)⟩, ⟨257, true, (133557/1000000)⟩, ⟨479, true, (122623/1000000)⟩, ⟨47, true, (3509/15625)⟩, ⟨346, true, (10839/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [12, 11, 94], ⟨24, true, (41469/100000)⟩⟩, ⟨.polynomial 59, [25, 12, 8], ⟨34, true, (410573/1000000)⟩⟩, ⟨.polynomial 60, [26, 101, 54], ⟨38, true, (187643/500000)⟩⟩, ⟨.polynomial 19, [9, 101, 8], ⟨49, true, (440199/1000000)⟩⟩, ⟨.polynomial 86, [106, 23, 88], ⟨15, true, (34877/125000)⟩⟩, ⟨.polynomial 81, [99, 14, 55], ⟨247, true, (202149/500000)⟩⟩, ⟨.polynomial 82, [100, 14, 55], ⟨249, true, (127483/250000)⟩⟩, ⟨.polynomial 22, [11, 25, 91], ⟨125, true, (384099/1000000)⟩⟩]
def state57 : List Endpoint := [⟨125, true, (384099/1000000)⟩, ⟨249, true, (127483/250000)⟩, ⟨247, true, (202149/500000)⟩, ⟨15, true, (34877/125000)⟩, ⟨49, true, (440199/1000000)⟩, ⟨38, true, (187643/500000)⟩, ⟨34, true, (410573/1000000)⟩, ⟨24, true, (41469/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 72, [15, 22, 59], ⟨134, true, (59003/125000)⟩⟩, ⟨.polynomial 74, [100, 61, 10], ⟨378, true, (352879/1000000)⟩⟩, ⟨.polynomial 83, [56, 55, 13], ⟨148, false, (146659/250000)⟩⟩, ⟨.polynomial 62, [97, 16, 92], ⟨149, true, (308623/1000000)⟩⟩, ⟨.polynomial 75, [2, 54], ⟨358, true, (40809/250000)⟩⟩, ⟨.polynomial 28, [8], ⟨13, true, (34877/125000)⟩⟩, ⟨.polynomial 29, [43], ⟨134, false, (334159/500000)⟩⟩, ⟨.polynomial 29, [6], ⟨145, false, (65997/125000)⟩⟩]
def state58 : List Endpoint := [⟨145, false, (65997/125000)⟩, ⟨134, false, (334159/500000)⟩, ⟨13, true, (34877/125000)⟩, ⟨358, true, (40809/250000)⟩, ⟨149, true, (308623/1000000)⟩, ⟨148, false, (146659/250000)⟩, ⟨378, true, (352879/1000000)⟩, ⟨134, true, (59003/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨145, false, (65997/125000)⟩, ⟨134, false, (334159/500000)⟩, ⟨13, true, (34877/125000)⟩, ⟨358, true, (40809/250000)⟩, ⟨149, true, (308623/1000000)⟩, ⟨148, false, (146659/250000)⟩, ⟨134, true, (59003/125000)⟩, ⟨125, true, (384099/1000000)⟩, ⟨249, true, (127483/250000)⟩, ⟨247, true, (202149/500000)⟩, ⟨15, true, (34877/125000)⟩, ⟨49, true, (440199/1000000)⟩, ⟨38, true, (187643/500000)⟩, ⟨34, true, (410573/1000000)⟩, ⟨24, true, (41469/100000)⟩, ⟨689, true, (209751/1000000)⟩, ⟨678, true, (16117/125000)⟩, ⟨568, true, (166777/1000000)⟩, ⟨168, true, (75417/500000)⟩, ⟨257, true, (133557/1000000)⟩, ⟨479, true, (122623/1000000)⟩, ⟨47, true, (3509/15625)⟩, ⟨346, true, (10839/100000)⟩, ⟨267, true, (6453/50000)⟩, ⟨58, true, (186539/500000)⟩, ⟨46, true, (3771/25000)⟩, ⟨26, true, (3417/20000)⟩, ⟨268, true, (21119/200000)⟩, ⟨136, true, (124891/1000000)⟩, ⟨48, true, (147203/1000000)⟩, ⟨178, true, (19997/200000)⟩, ⟨137, true, (174081/1000000)⟩, ⟨127, true, (78771/500000)⟩, ⟨17, true, (11627/125000)⟩, ⟨14, true, (63809/250000)⟩, ⟨489, true, (21107/200000)⟩, ⟨148, true, (3171/20000)⟩, ⟨345, true, (24901/200000)⟩, ⟨36, true, (151343/1000000)⟩, ⟨123, true, (56529/500000)⟩, ⟨145, true, (165841/500000)⟩, ⟨124, true, (524621/1000000)⟩, ⟨69, true, (76277/200000)⟩, ⟨39, true, (132803/250000)⟩, ⟨457, true, (72841/500000)⟩, ⟨478, false, (114611/250000)⟩, ⟨347, false, (20701/40000)⟩, ⟨126, true, (96439/500000)⟩, ⟨478, true, (109503/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨348, false, (88892181/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 45, 52, 53, 54, 56, 57, 59, 63, 64, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 87, [37], ⟨135, false, (175099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 79, 26, 27, 13, 80, 78], ⟨368, true, (131047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [64, 29, 85, 28, 91, 62], ⟨36, false, (6717/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 30, 86, 29, 37, 44, 39], ⟨146, true, (48381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 31, 87, 30, 25, 13, 52], ⟨467, true, (184029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 32, 88, 31, 16, 13, 40], ⟨469, true, (30367/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 4, 89, 44, 39, 37, 36], ⟨167, true, (108291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 75, 40, 93, 36, 79, 43], ⟨478, true, (54937/500000)⟩⟩]
def state59 : List Endpoint := [⟨478, true, (54937/500000)⟩, ⟨167, true, (108291/1000000)⟩, ⟨469, true, (30367/125000)⟩, ⟨467, true, (184029/1000000)⟩, ⟨146, true, (48381/200000)⟩, ⟨36, false, (6717/20000)⟩, ⟨368, true, (131047/1000000)⟩, ⟨135, false, (175099/200000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 4, 55, 86, 63, 57], ⟨169, false, (102577/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [55, 4, 84, 31, 11, 43, 42], ⟨16, true, (188307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [56, 5, 85, 32, 49, 51, 42], ⟨126, true, (196333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [57, 6, 86, 33, 12, 81], ⟨146, false, (388771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [58, 7, 87, 34, 65, 57], ⟨468, false, (10593/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [64, 31, 11, 41, 50, 53, 85], ⟨456, true, (72609/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [64, 29, 88, 12, 26, 57], ⟨36, true, (151471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 83, 85, 59, 28, 102, 17], ⟨37, true, (17317/50000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (17317/50000)⟩, ⟨36, true, (151471/1000000)⟩, ⟨456, true, (72609/500000)⟩, ⟨468, false, (10593/31250)⟩, ⟨146, false, (388771/1000000)⟩, ⟨126, true, (196333/1000000)⟩, ⟨16, true, (188307/1000000)⟩, ⟨169, false, (102577/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [16, 84, 86, 60, 50, 26], ⟨17, true, (18821/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [17, 85, 87, 61, 58, 24], ⟨127, true, (32013/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 86, 88, 62, 72, 19], ⟨347, false, (515723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [19, 87, 89, 63, 56, 18], ⟨357, false, (272569/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [20, 88, 90, 64, 26, 96], ⟨137, true, (88221/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 86, 41, 91, 46, 11, 63], ⟨67, true, (9833/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 86, 87, 15, 62, 8, 93], ⟨457, true, (36437/250000)⟩⟩, ⟨.polynomial 34, [8, 106, 21], ⟨38, true, (187759/500000)⟩⟩]
def state61 : List Endpoint := [⟨38, true, (187759/500000)⟩, ⟨457, true, (36437/250000)⟩, ⟨67, true, (9833/50000)⟩, ⟨137, true, (88221/500000)⟩, ⟨357, false, (272569/500000)⟩, ⟨347, false, (515723/1000000)⟩, ⟨127, true, (32013/200000)⟩, ⟨17, true, (18821/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨38, true, (187759/500000)⟩, ⟨457, true, (36437/250000)⟩, ⟨67, true, (9833/50000)⟩, ⟨137, true, (88221/500000)⟩, ⟨357, false, (272569/500000)⟩, ⟨347, false, (515723/1000000)⟩, ⟨127, true, (32013/200000)⟩, ⟨17, true, (18821/200000)⟩, ⟨37, true, (17317/50000)⟩, ⟨468, false, (10593/31250)⟩, ⟨146, false, (388771/1000000)⟩, ⟨126, true, (196333/1000000)⟩, ⟨478, true, (54937/500000)⟩, ⟨167, true, (108291/1000000)⟩, ⟨469, true, (30367/125000)⟩, ⟨467, true, (184029/1000000)⟩, ⟨146, true, (48381/200000)⟩, ⟨36, false, (6717/20000)⟩, ⟨368, true, (131047/1000000)⟩, ⟨135, false, (175099/200000)⟩, ⟨145, false, (65997/125000)⟩, ⟨134, false, (334159/500000)⟩, ⟨13, true, (34877/125000)⟩, ⟨358, true, (40809/250000)⟩, ⟨149, true, (308623/1000000)⟩, ⟨148, false, (146659/250000)⟩, ⟨24, true, (41469/100000)⟩, ⟨678, true, (16117/125000)⟩, ⟨568, true, (166777/1000000)⟩, ⟨168, true, (75417/500000)⟩, ⟨257, true, (133557/1000000)⟩, ⟨346, true, (10839/100000)⟩, ⟨267, true, (6453/50000)⟩, ⟨58, true, (186539/500000)⟩, ⟨46, true, (3771/25000)⟩, ⟨136, true, (124891/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 38, 40, 41, 42, 43, 46, 47, 48, 49, 52, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 35, [8, 68, 59], ⟨39, true, (26617/50000)⟩⟩, ⟨.polynomial 88, [73, 8, 55], ⟨15, true, (56021/200000)⟩⟩, ⟨.polynomial 64, [4, 70, 52], ⟨69, true, (19133/50000)⟩⟩, ⟨.polynomial 36, [67, 14, 19], ⟨124, true, (265619/500000)⟩⟩, ⟨.polynomial 37, [34, 10, 58], ⟨125, true, (193311/500000)⟩⟩, ⟨.polynomial 76, [36, 40, 21], ⟨134, true, (237593/500000)⟩⟩, ⟨.polynomial 38, [37, 67, 21], ⟨347, true, (385419/1000000)⟩⟩, ⟨.polynomial 39, [38, 67, 21], ⟨349, true, (222163/500000)⟩⟩]
def state62 : List Endpoint := [⟨349, true, (222163/500000)⟩, ⟨347, true, (385419/1000000)⟩, ⟨134, true, (237593/500000)⟩, ⟨125, true, (193311/500000)⟩, ⟨124, true, (265619/500000)⟩, ⟨69, true, (19133/50000)⟩, ⟨15, true, (56021/200000)⟩, ⟨39, true, (26617/50000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 40, [43, 26, 37], ⟨138, true, (101693/250000)⟩⟩, ⟨.polynomial 77, [12, 68, 60], ⟨139, true, (181221/500000)⟩⟩, ⟨.polynomial 41, [71, 28, 37], ⟨378, true, (352983/1000000)⟩⟩, ⟨.polynomial 42, [12, 67, 65], ⟨145, true, (82937/250000)⟩⟩, ⟨.polynomial 43, [25, 63, 62], ⟨169, true, (294291/1000000)⟩⟩, ⟨.polynomial 65, [88, 4, 35, 78, 59], ⟨123, true, (56683/500000)⟩⟩, ⟨.polynomial 66, [89, 75, 22, 80, 31], ⟨237, true, (121657/1000000)⟩⟩, ⟨.polynomial 45, [90, 75, 14, 81, 32], ⟨239, true, (86581/500000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (86581/500000)⟩, ⟨237, true, (121657/1000000)⟩, ⟨123, true, (56683/500000)⟩, ⟨169, true, (294291/1000000)⟩, ⟨145, true, (82937/250000)⟩, ⟨378, true, (352983/1000000)⟩, ⟨139, true, (181221/500000)⟩, ⟨138, true, (101693/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 46, [16, 76, 15, 34, 53], ⟨36, true, (151717/1000000)⟩⟩, ⟨.polynomial 1, [11, 75, 80, 5, 42], ⟨345, true, (31981/250000)⟩⟩, ⟨.polynomial 1, [12, 76, 81, 6, 58], ⟨148, true, (79779/500000)⟩⟩, ⟨.polynomial 67, [82, 76, 11, 77, 59], ⟨489, true, (106247/1000000)⟩⟩, ⟨.polynomial 48, [42, 8, 18, 14, 39], ⟨14, true, (257757/1000000)⟩⟩, ⟨.polynomial 85, [0, 75, 19, 77, 41], ⟨17, true, (94741/1000000)⟩⟩, ⟨.polynomial 4, [18, 76, 17, 78, 42], ⟨127, true, (6467/40000)⟩⟩, ⟨.polynomial 5, [17, 77, 85, 79, 43], ⟨137, true, (176999/1000000)⟩⟩]
def state64 : List Endpoint := [⟨137, true, (176999/1000000)⟩, ⟨127, true, (6467/40000)⟩, ⟨17, true, (94741/1000000)⟩, ⟨14, true, (257757/1000000)⟩, ⟨489, true, (106247/1000000)⟩, ⟨148, true, (79779/500000)⟩, ⟨345, true, (31981/250000)⟩, ⟨36, true, (151717/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [0, 36, 13, 80, 29], ⟨178, true, (50681/500000)⟩⟩, ⟨.polynomial 6, [25, 83, 58, 88, 64], ⟨48, true, (74011/500000)⟩⟩, ⟨.polynomial 11, [13, 93, 86, 22, 16, 90, 68], ⟨136, true, (126049/1000000)⟩⟩, ⟨.polynomial 69, [39, 93, 16, 91, 90, 59, 32], ⟨268, true, (5337/50000)⟩⟩, ⟨.polynomial 70, [54, 89, 92, 36, 62, 13, 33], ⟨26, true, (86409/500000)⟩⟩, ⟨.polynomial 50, [84, 28, 98, 21, 3, 89, 66], ⟨46, true, (37897/250000)⟩⟩, ⟨.polynomial 51, [103, 11, 53, 9, 30, 18, 51], ⟨58, true, (375817/1000000)⟩⟩, ⟨.polynomial 79, [97, 87, 92, 27, 16, 47, 52], ⟨267, true, (130901/1000000)⟩⟩]
def state65 : List Endpoint := [⟨267, true, (130901/1000000)⟩, ⟨58, true, (375817/1000000)⟩, ⟨46, true, (37897/250000)⟩, ⟨26, true, (86409/500000)⟩, ⟨268, true, (5337/50000)⟩, ⟨136, true, (126049/1000000)⟩, ⟨48, true, (74011/500000)⟩, ⟨178, true, (50681/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 80, [98, 56, 92, 28, 16, 48, 53], ⟨269, true, (44887/250000)⟩⟩, ⟨.polynomial 54, [108, 88, 98, 3, 33, 97, 81], ⟨346, true, (6789/62500)⟩⟩, ⟨.polynomial 12, [107, 90, 32, 27, 56, 35, 53], ⟨47, true, (28253/125000)⟩⟩, ⟨.polynomial 55, [28, 88, 94, 23, 27, 89, 54], ⟨479, true, (6169/50000)⟩⟩, ⟨.polynomial 13, [62, 90, 32, 108, 110, 37, 81], ⟨257, true, (13483/100000)⟩⟩, ⟨.polynomial 16, [99, 106, 35, 55, 59, 65, 84], ⟨168, true, (15117/100000)⟩⟩, ⟨.polynomial 56, [20, 0, 26, 56, 100, 93, 59], ⟨568, true, (167693/1000000)⟩⟩, ⟨.polynomial 71, [95, 57, 15, 94, 32, 1, 60], ⟨678, true, (26009/200000)⟩⟩]
def state66 : List Endpoint := [⟨678, true, (26009/200000)⟩, ⟨568, true, (167693/1000000)⟩, ⟨168, true, (15117/100000)⟩, ⟨257, true, (13483/100000)⟩, ⟨479, true, (6169/50000)⟩, ⟨47, true, (28253/125000)⟩, ⟨346, true, (6789/62500)⟩, ⟨269, true, (44887/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨678, true, (26009/200000)⟩, ⟨568, true, (167693/1000000)⟩, ⟨168, true, (15117/100000)⟩, ⟨257, true, (13483/100000)⟩, ⟨479, true, (6169/50000)⟩, ⟨47, true, (28253/125000)⟩, ⟨346, true, (6789/62500)⟩, ⟨269, true, (44887/250000)⟩, ⟨267, true, (130901/1000000)⟩, ⟨58, true, (375817/1000000)⟩, ⟨46, true, (37897/250000)⟩, ⟨26, true, (86409/500000)⟩, ⟨268, true, (5337/50000)⟩, ⟨136, true, (126049/1000000)⟩, ⟨48, true, (74011/500000)⟩, ⟨178, true, (50681/500000)⟩, ⟨137, true, (176999/1000000)⟩, ⟨127, true, (6467/40000)⟩, ⟨17, true, (94741/1000000)⟩, ⟨14, true, (257757/1000000)⟩, ⟨489, true, (106247/1000000)⟩, ⟨148, true, (79779/500000)⟩, ⟨345, true, (31981/250000)⟩, ⟨36, true, (151717/1000000)⟩, ⟨123, true, (56683/500000)⟩, ⟨145, true, (82937/250000)⟩, ⟨139, true, (181221/500000)⟩, ⟨349, true, (222163/500000)⟩, ⟨124, true, (265619/500000)⟩, ⟨69, true, (19133/50000)⟩, ⟨39, true, (26617/50000)⟩, ⟨457, true, (36437/250000)⟩, ⟨357, false, (272569/500000)⟩, ⟨347, false, (515723/1000000)⟩, ⟨468, false, (10593/31250)⟩, ⟨146, false, (388771/1000000)⟩, ⟨126, true, (196333/1000000)⟩, ⟨478, true, (54937/500000)⟩, ⟨469, true, (30367/125000)⟩, ⟨467, true, (184029/1000000)⟩, ⟨146, true, (48381/200000)⟩, ⟨368, true, (131047/1000000)⟩, ⟨134, false, (334159/500000)⟩, ⟨149, true, (308623/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 30, 32, 36, 37, 39, 41, 44, 45, 49, 50, 51, 52, 54, 55, 56, 58, 61, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [43, 41, 26, 63, 27, 2, 42], ⟨689, true, (3304/15625)⟩⟩, ⟨.polynomial 58, [12, 11, 73], ⟨24, true, (208703/500000)⟩⟩, ⟨.polynomial 59, [25, 12, 8], ⟨34, true, (411929/1000000)⟩⟩, ⟨.polynomial 60, [26, 80, 44], ⟨38, true, (93941/250000)⟩⟩, ⟨.polynomial 19, [9, 80, 8], ⟨49, true, (110601/250000)⟩⟩, ⟨.polynomial 86, [85, 23, 67], ⟨15, true, (280741/1000000)⟩⟩, ⟨.polynomial 81, [78, 14, 45], ⟨247, true, (40793/100000)⟩⟩, ⟨.polynomial 82, [79, 14, 45], ⟨249, true, (128871/250000)⟩⟩]
def state67 : List Endpoint := [⟨249, true, (128871/250000)⟩, ⟨247, true, (40793/100000)⟩, ⟨15, true, (280741/1000000)⟩, ⟨49, true, (110601/250000)⟩, ⟨38, true, (93941/250000)⟩, ⟨34, true, (411929/1000000)⟩, ⟨24, true, (208703/500000)⟩, ⟨689, true, (3304/15625)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 22, [11, 25, 70], ⟨125, true, (77901/200000)⟩⟩, ⟨.polynomial 72, [15, 22, 49], ⟨134, true, (238289/500000)⟩⟩, ⟨.polynomial 74, [79, 51, 10], ⟨378, true, (88523/250000)⟩⟩, ⟨.polynomial 83, [46, 45, 13], ⟨148, false, (576577/1000000)⟩⟩, ⟨.polynomial 62, [76, 16, 71], ⟨149, true, (15469/50000)⟩⟩, ⟨.polynomial 75, [2, 45], ⟨358, true, (82701/500000)⟩⟩, ⟨.polynomial 28, [8], ⟨13, true, (280741/1000000)⟩⟩, ⟨.polynomial 29, [40], ⟨134, false, (167063/250000)⟩⟩]
def state68 : List Endpoint := [⟨134, false, (167063/250000)⟩, ⟨13, true, (280741/1000000)⟩, ⟨358, true, (82701/500000)⟩, ⟨149, true, (15469/50000)⟩, ⟨148, false, (576577/1000000)⟩, ⟨378, true, (88523/250000)⟩, ⟨134, true, (238289/500000)⟩, ⟨125, true, (77901/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 29, [6], ⟨145, false, (261711/500000)⟩⟩, ⟨.polynomial 87, [39], ⟨135, false, (218019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 90, 28, 29, 14, 91, 89], ⟨368, true, (131111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [75, 31, 96, 30, 102, 73], ⟨36, false, (83659/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 32, 97, 31, 39, 48, 41], ⟨146, true, (30551/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 33, 98, 32, 26, 14, 58], ⟨467, true, (46359/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [78, 34, 99, 33, 17, 14, 42], ⟨469, true, (245517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [77, 4, 100, 46, 41, 39, 38], ⟨167, true, (27531/250000)⟩⟩]
def state69 : List Endpoint := [⟨167, true, (27531/250000)⟩, ⟨469, true, (245517/1000000)⟩, ⟨467, true, (46359/250000)⟩, ⟨146, true, (30551/125000)⟩, ⟨36, false, (83659/250000)⟩, ⟨368, true, (131111/1000000)⟩, ⟨135, false, (218019/250000)⟩, ⟨145, false, (261711/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 86, 42, 104, 38, 90, 45], ⟨478, true, (110131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [76, 4, 61, 97, 74, 69], ⟨169, false, (64107/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 4, 95, 32, 11, 45, 44], ⟨16, true, (23877/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [60, 5, 96, 33, 51, 55, 44], ⟨126, true, (39779/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [74, 30, 9, 41, 50, 53, 94], ⟨456, true, (146017/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [74, 28, 97, 10, 25, 59], ⟨36, true, (151799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 92, 94, 61, 27, 111, 15], ⟨37, true, (348279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [14, 93, 95, 62, 50, 25], ⟨17, true, (47839/500000)⟩⟩]
def state70 : List Endpoint := [⟨17, true, (47839/500000)⟩, ⟨37, true, (348279/1000000)⟩, ⟨36, true, (151799/1000000)⟩, ⟨456, true, (146017/1000000)⟩, ⟨126, true, (39779/200000)⟩, ⟨16, true, (23877/125000)⟩, ⟨169, false, (64107/125000)⟩, ⟨478, true, (110131/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨17, true, (47839/500000)⟩, ⟨37, true, (348279/1000000)⟩, ⟨36, true, (151799/1000000)⟩, ⟨456, true, (146017/1000000)⟩, ⟨126, true, (39779/200000)⟩, ⟨16, true, (23877/125000)⟩, ⟨169, false, (64107/125000)⟩, ⟨478, true, (110131/1000000)⟩, ⟨167, true, (27531/250000)⟩, ⟨469, true, (245517/1000000)⟩, ⟨467, true, (46359/250000)⟩, ⟨146, true, (30551/125000)⟩, ⟨36, false, (83659/250000)⟩, ⟨368, true, (131111/1000000)⟩, ⟨135, false, (218019/250000)⟩, ⟨145, false, (261711/500000)⟩, ⟨134, false, (167063/250000)⟩, ⟨13, true, (280741/1000000)⟩, ⟨358, true, (82701/500000)⟩, ⟨149, true, (15469/50000)⟩, ⟨148, false, (576577/1000000)⟩, ⟨134, true, (238289/500000)⟩, ⟨125, true, (77901/200000)⟩, ⟨24, true, (208703/500000)⟩, ⟨678, true, (26009/200000)⟩, ⟨568, true, (167693/1000000)⟩, ⟨168, true, (15117/100000)⟩, ⟨257, true, (13483/100000)⟩, ⟨479, true, (6169/50000)⟩, ⟨346, true, (6789/62500)⟩, ⟨267, true, (130901/1000000)⟩, ⟨58, true, (375817/1000000)⟩, ⟨46, true, (37897/250000)⟩, ⟨136, true, (126049/1000000)⟩, ⟨145, true, (82937/250000)⟩, ⟨124, true, (265619/500000)⟩, ⟨69, true, (19133/50000)⟩, ⟨457, true, (36437/250000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 30, 32, 33, 34, 35, 36, 38, 40, 41, 42, 45, 57, 60, 61, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [15, 56, 58, 37, 35, 22], ⟨127, true, (81797/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 57, 59, 38, 43, 17], ⟨347, false, (514353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 58, 60, 39, 23, 66], ⟨137, true, (178787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 56, 31, 61, 35, 8, 39], ⟨67, true, (19797/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 56, 57, 12, 38, 7, 63], ⟨457, true, (145907/1000000)⟩⟩, ⟨.polynomial 34, [7, 76, 18], ⟨38, true, (37591/100000)⟩⟩, ⟨.polynomial 35, [7, 76, 67], ⟨39, true, (534279/1000000)⟩⟩, ⟨.polynomial 88, [81, 7, 63], ⟨15, true, (140839/500000)⟩⟩]
def state71 : List Endpoint := [⟨15, true, (140839/500000)⟩, ⟨39, true, (534279/1000000)⟩, ⟨38, true, (37591/100000)⟩, ⟨457, true, (145907/1000000)⟩, ⟨67, true, (19797/100000)⟩, ⟨137, true, (178787/1000000)⟩, ⟨347, false, (514353/1000000)⟩, ⟨127, true, (81797/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [4, 78, 60], ⟨69, true, (38397/100000)⟩⟩, ⟨.polynomial 36, [75, 13, 20], ⟨124, true, (536303/1000000)⟩⟩, ⟨.polynomial 37, [37, 9, 66], ⟨125, true, (6116/15625)⟩⟩, ⟨.polynomial 76, [40, 44, 22], ⟨134, true, (479081/1000000)⟩⟩, ⟨.polynomial 38, [41, 75, 22], ⟨347, true, (19353/50000)⟩⟩, ⟨.polynomial 39, [42, 75, 22], ⟨349, true, (447141/1000000)⟩⟩, ⟨.polynomial 40, [47, 27, 40], ⟨138, true, (40833/100000)⟩⟩, ⟨.polynomial 77, [12, 76, 68], ⟨139, true, (364787/1000000)⟩⟩]
def state72 : List Endpoint := [⟨139, true, (364787/1000000)⟩, ⟨138, true, (40833/100000)⟩, ⟨349, true, (447141/1000000)⟩, ⟨347, true, (19353/50000)⟩, ⟨134, true, (479081/1000000)⟩, ⟨125, true, (6116/15625)⟩, ⟨124, true, (536303/1000000)⟩, ⟨69, true, (38397/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 41, [79, 29, 40], ⟨378, true, (88539/250000)⟩⟩, ⟨.polynomial 42, [12, 75, 73], ⟨145, true, (331907/1000000)⟩⟩, ⟨.polynomial 43, [26, 71, 70], ⟨169, true, (74031/250000)⟩⟩, ⟨.polynomial 65, [96, 4, 36, 86, 67], ⟨123, true, (113909/1000000)⟩⟩, ⟨.polynomial 66, [97, 83, 21, 88, 32], ⟨237, true, (122637/1000000)⟩⟩, ⟨.polynomial 45, [98, 83, 14, 89, 33], ⟨239, true, (174329/1000000)⟩⟩, ⟨.polynomial 46, [16, 84, 15, 35, 61], ⟨36, true, (152187/1000000)⟩⟩, ⟨.polynomial 1, [11, 83, 88, 5, 43], ⟨345, true, (130809/1000000)⟩⟩]
def state73 : List Endpoint := [⟨345, true, (130809/1000000)⟩, ⟨36, true, (152187/1000000)⟩, ⟨239, true, (174329/1000000)⟩, ⟨237, true, (122637/1000000)⟩, ⟨123, true, (113909/1000000)⟩, ⟨169, true, (74031/250000)⟩, ⟨145, true, (331907/1000000)⟩, ⟨378, true, (88539/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 1, [12, 84, 89, 6, 66], ⟨148, true, (160359/1000000)⟩⟩, ⟨.polynomial 67, [90, 84, 11, 85, 67], ⟨489, true, (26701/250000)⟩⟩, ⟨.polynomial 48, [43, 8, 18, 14, 40], ⟨14, true, (26159/100000)⟩⟩, ⟨.polynomial 85, [0, 83, 19, 85, 42], ⟨17, true, (48263/500000)⟩⟩, ⟨.polynomial 4, [18, 84, 17, 86, 43], ⟨127, true, (32967/200000)⟩⟩, ⟨.polynomial 5, [17, 85, 93, 87, 44], ⟨137, true, (179231/1000000)⟩⟩, ⟨.polynomial 84, [0, 37, 13, 88, 28], ⟨178, true, (10241/100000)⟩⟩, ⟨.polynomial 6, [25, 91, 62, 96, 72], ⟨48, true, (148641/1000000)⟩⟩]
def state74 : List Endpoint := [⟨48, true, (148641/1000000)⟩, ⟨178, true, (10241/100000)⟩, ⟨137, true, (179231/1000000)⟩, ⟨127, true, (32967/200000)⟩, ⟨17, true, (48263/500000)⟩, ⟨14, true, (26159/100000)⟩, ⟨489, true, (26701/250000)⟩, ⟨148, true, (160359/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 11, [13, 101, 94, 22, 16, 98, 76], ⟨136, true, (127029/1000000)⟩⟩, ⟨.polynomial 69, [40, 101, 16, 99, 98, 63, 31], ⟨268, true, (21523/200000)⟩⟩, ⟨.polynomial 70, [57, 97, 100, 35, 66, 13, 32], ⟨26, true, (87293/500000)⟩⟩, ⟨.polynomial 50, [92, 28, 106, 21, 3, 97, 74], ⟨46, true, (19039/125000)⟩⟩, ⟨.polynomial 51, [111, 11, 54, 9, 30, 18, 52], ⟨58, true, (189279/500000)⟩⟩, ⟨.polynomial 79, [105, 95, 100, 27, 16, 48, 53], ⟨267, true, (132433/1000000)⟩⟩, ⟨.polynomial 80, [106, 57, 100, 28, 16, 49, 54], ⟨269, true, (45363/250000)⟩⟩, ⟨.polynomial 54, [116, 96, 106, 3, 33, 105, 89], ⟨346, true, (108819/1000000)⟩⟩]
def state75 : List Endpoint := [⟨346, true, (108819/1000000)⟩, ⟨269, true, (45363/250000)⟩, ⟨267, true, (132433/1000000)⟩, ⟨58, true, (189279/500000)⟩, ⟨46, true, (19039/125000)⟩, ⟨26, true, (87293/500000)⟩, ⟨268, true, (21523/200000)⟩, ⟨136, true, (127029/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨346, true, (108819/1000000)⟩, ⟨269, true, (45363/250000)⟩, ⟨267, true, (132433/1000000)⟩, ⟨58, true, (189279/500000)⟩, ⟨46, true, (19039/125000)⟩, ⟨26, true, (87293/500000)⟩, ⟨268, true, (21523/200000)⟩, ⟨136, true, (127029/1000000)⟩, ⟨48, true, (148641/1000000)⟩, ⟨178, true, (10241/100000)⟩, ⟨137, true, (179231/1000000)⟩, ⟨127, true, (32967/200000)⟩, ⟨17, true, (48263/500000)⟩, ⟨14, true, (26159/100000)⟩, ⟨489, true, (26701/250000)⟩, ⟨148, true, (160359/1000000)⟩, ⟨345, true, (130809/1000000)⟩, ⟨36, true, (152187/1000000)⟩, ⟨123, true, (113909/1000000)⟩, ⟨145, true, (331907/1000000)⟩, ⟨139, true, (364787/1000000)⟩, ⟨349, true, (447141/1000000)⟩, ⟨347, true, (19353/50000)⟩, ⟨124, true, (536303/1000000)⟩, ⟨69, true, (38397/100000)⟩, ⟨15, true, (140839/500000)⟩, ⟨39, true, (534279/1000000)⟩, ⟨457, true, (145907/1000000)⟩, ⟨347, false, (514353/1000000)⟩, ⟨126, true, (39779/200000)⟩, ⟨478, true, (110131/1000000)⟩, ⟨469, true, (245517/1000000)⟩, ⟨467, true, (46359/250000)⟩, ⟨146, true, (30551/125000)⟩, ⟨368, true, (131111/1000000)⟩, ⟨135, false, (218019/250000)⟩, ⟨134, false, (167063/250000)⟩, ⟨13, true, (280741/1000000)⟩, ⟨149, true, (15469/50000)⟩, ⟨24, true, (208703/500000)⟩, ⟨568, true, (167693/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 26, 27, 30, 31, 32, 33, 35, 38, 44, 47, 49, 50, 51, 53, 54, 56, 57, 59, 63, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 12, [78, 61, 25, 22, 37, 27, 35], ⟨47, true, (9139/40000)⟩⟩, ⟨.polynomial 55, [23, 59, 65, 20, 22, 60, 36], ⟨479, true, (31089/250000)⟩⟩, ⟨.polynomial 13, [41, 61, 25, 79, 81, 29, 52], ⟨257, true, (135811/1000000)⟩⟩, ⟨.polynomial 16, [70, 77, 28, 37, 40, 43, 55], ⟨168, true, (152047/1000000)⟩⟩, ⟨.polynomial 71, [65, 38, 14, 64, 26, 0, 40], ⟨678, true, (131257/1000000)⟩⟩, ⟨.polynomial 57, [43, 39, 25, 65, 26, 1, 41], ⟨689, true, (42641/200000)⟩⟩, ⟨.polynomial 58, [11, 10, 75], ⟨24, true, (209949/500000)⟩⟩, ⟨.polynomial 59, [24, 11, 7], ⟨34, true, (206659/500000)⟩⟩]
def state76 : List Endpoint := [⟨34, true, (206659/500000)⟩, ⟨24, true, (209949/500000)⟩, ⟨689, true, (42641/200000)⟩, ⟨678, true, (131257/1000000)⟩, ⟨168, true, (152047/1000000)⟩, ⟨257, true, (135811/1000000)⟩, ⟨479, true, (31089/250000)⟩, ⟨47, true, (9139/40000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 60, [25, 82, 42], ⟨38, true, (188149/500000)⟩⟩, ⟨.polynomial 19, [8, 82, 7], ⟨49, true, (445831/1000000)⟩⟩, ⟨.polynomial 86, [87, 22, 69], ⟨15, true, (141263/500000)⟩⟩, ⟨.polynomial 81, [80, 13, 43], ⟨247, true, (410869/1000000)⟩⟩, ⟨.polynomial 82, [81, 13, 43], ⟨249, true, (519969/1000000)⟩⟩, ⟨.polynomial 22, [10, 24, 72], ⟨125, true, (196823/500000)⟩⟩, ⟨.polynomial 72, [14, 21, 47], ⟨134, true, (7504/15625)⟩⟩, ⟨.polynomial 61, [15, 81, 47], ⟨347, true, (77451/200000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (77451/200000)⟩, ⟨134, true, (7504/15625)⟩, ⟨125, true, (196823/500000)⟩, ⟨249, true, (519969/1000000)⟩, ⟨247, true, (410869/1000000)⟩, ⟨15, true, (141263/500000)⟩, ⟨49, true, (445831/1000000)⟩, ⟨38, true, (188149/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 27, [0, 61], ⟨357, true, (52303/250000)⟩⟩, ⟨.polynomial 28, [6], ⟨13, true, (141263/500000)⟩⟩, ⟨.polynomial 29, [37], ⟨134, false, (668093/1000000)⟩⟩, ⟨.polynomial 29, [4], ⟨145, false, (8121/15625)⟩⟩, ⟨.polynomial 87, [36], ⟨135, false, (869191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 90, 25, 26, 12, 91, 89], ⟨368, true, (131183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [75, 28, 96, 27, 102, 73], ⟨36, false, (333709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 29, 97, 28, 36, 46, 38], ⟨146, true, (61683/250000)⟩⟩]
def state78 : List Endpoint := [⟨146, true, (61683/250000)⟩, ⟨36, false, (333709/1000000)⟩, ⟨368, true, (131183/1000000)⟩, ⟨135, false, (869191/1000000)⟩, ⟨145, false, (8121/15625)⟩, ⟨134, false, (668093/1000000)⟩, ⟨13, true, (141263/500000)⟩, ⟨357, true, (52303/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 30, 98, 29, 23, 12, 54], ⟨467, true, (186799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [78, 31, 99, 30, 15, 12, 39], ⟨469, true, (123949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [77, 4, 100, 43, 38, 36, 35], ⟨167, true, (111789/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 86, 39, 104, 35, 90, 42], ⟨478, true, (27583/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [76, 4, 57, 97, 74, 69], ⟨169, false, (102567/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [57, 4, 95, 29, 11, 42, 41], ⟨16, true, (193921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [58, 5, 96, 30, 48, 53, 41], ⟨126, true, (6283/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [74, 27, 9, 38, 47, 50, 94], ⟨456, true, (2293/15625)⟩⟩]
def state79 : List Endpoint := [⟨456, true, (2293/15625)⟩, ⟨126, true, (6283/31250)⟩, ⟨16, true, (193921/1000000)⟩, ⟨169, false, (102567/200000)⟩, ⟨478, true, (27583/250000)⟩, ⟨167, true, (111789/1000000)⟩, ⟨469, true, (123949/500000)⟩, ⟨467, true, (186799/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨456, true, (2293/15625)⟩, ⟨126, true, (6283/31250)⟩, ⟨16, true, (193921/1000000)⟩, ⟨169, false, (102567/200000)⟩, ⟨478, true, (27583/250000)⟩, ⟨167, true, (111789/1000000)⟩, ⟨469, true, (123949/500000)⟩, ⟨467, true, (186799/1000000)⟩, ⟨146, true, (61683/250000)⟩, ⟨36, false, (333709/1000000)⟩, ⟨368, true, (131183/1000000)⟩, ⟨135, false, (869191/1000000)⟩, ⟨145, false, (8121/15625)⟩, ⟨134, false, (668093/1000000)⟩, ⟨13, true, (141263/500000)⟩, ⟨357, true, (52303/250000)⟩, ⟨134, true, (7504/15625)⟩, ⟨125, true, (196823/500000)⟩, ⟨15, true, (141263/500000)⟩, ⟨38, true, (188149/500000)⟩, ⟨34, true, (206659/500000)⟩, ⟨24, true, (209949/500000)⟩, ⟨689, true, (42641/200000)⟩, ⟨678, true, (131257/1000000)⟩, ⟨168, true, (152047/1000000)⟩, ⟨257, true, (135811/1000000)⟩, ⟨479, true, (31089/250000)⟩, ⟨346, true, (108819/1000000)⟩, ⟨267, true, (132433/1000000)⟩, ⟨58, true, (189279/500000)⟩, ⟨46, true, (19039/125000)⟩, ⟨136, true, (127029/1000000)⟩, ⟨14, true, (26159/100000)⟩, ⟨145, true, (331907/1000000)⟩, ⟨124, true, (536303/1000000)⟩, ⟨69, true, (38397/100000)⟩, ⟨39, true, (534279/1000000)⟩, ⟨457, true, (145907/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 39, 45, 51, 55, 56, 58, 59, 73, 74, 76, 77, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [39, 22, 56, 10, 19, 36], ⟨36, true, (30459/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 51, 53, 38, 21, 70, 15], ⟨37, true, (350151/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [14, 52, 54, 39, 34, 20], ⟨17, true, (1217/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [15, 53, 55, 40, 37, 20], ⟨127, true, (166399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 54, 56, 41, 45, 17], ⟨347, false, (256581/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 55, 57, 42, 21, 63], ⟨137, true, (18071/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 53, 32, 58, 36, 8, 41], ⟨67, true, (39867/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 53, 54, 12, 40, 7, 60], ⟨457, true, (18259/125000)⟩⟩]
def state80 : List Endpoint := [⟨457, true, (18259/125000)⟩, ⟨67, true, (39867/200000)⟩, ⟨137, true, (18071/100000)⟩, ⟨347, false, (256581/500000)⟩, ⟨127, true, (166399/1000000)⟩, ⟨17, true, (1217/12500)⟩, ⟨37, true, (350151/1000000)⟩, ⟨36, true, (30459/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 34, [7, 73, 18], ⟨38, true, (188239/500000)⟩⟩, ⟨.polynomial 35, [7, 73, 64], ⟨39, true, (536151/1000000)⟩⟩, ⟨.polynomial 88, [78, 7, 60], ⟨15, true, (1771/6250)⟩⟩, ⟨.polynomial 64, [4, 75, 57], ⟨69, true, (77067/200000)⟩⟩, ⟨.polynomial 36, [72, 13, 20], ⟨124, true, (135197/250000)⟩⟩, ⟨.polynomial 37, [38, 9, 63], ⟨125, true, (39521/100000)⟩⟩, ⟨.polynomial 76, [41, 45, 22], ⟨134, true, (24129/50000)⟩⟩, ⟨.polynomial 38, [42, 72, 22], ⟨347, true, (194309/500000)⟩⟩]
def state81 : List Endpoint := [⟨347, true, (194309/500000)⟩, ⟨134, true, (24129/50000)⟩, ⟨125, true, (39521/100000)⟩, ⟨124, true, (135197/250000)⟩, ⟨69, true, (77067/200000)⟩, ⟨15, true, (1771/6250)⟩, ⟨39, true, (536151/1000000)⟩, ⟨38, true, (188239/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 39, [43, 72, 22], ⟨349, true, (449717/1000000)⟩⟩, ⟨.polynomial 40, [48, 27, 41], ⟨138, true, (410259/1000000)⟩⟩, ⟨.polynomial 77, [12, 73, 65], ⟨139, true, (36671/100000)⟩⟩, ⟨.polynomial 41, [76, 29, 42], ⟨378, true, (4443/12500)⟩⟩, ⟨.polynomial 42, [12, 72, 70], ⟨145, true, (41509/125000)⟩⟩, ⟨.polynomial 43, [26, 68, 67], ⟨169, true, (297789/1000000)⟩⟩, ⟨.polynomial 65, [93, 4, 36, 83, 65], ⟨123, true, (114523/1000000)⟩⟩, ⟨.polynomial 66, [94, 80, 21, 85, 32], ⟨237, true, (123499/1000000)⟩⟩]
def state82 : List Endpoint := [⟨237, true, (123499/1000000)⟩, ⟨123, true, (114523/1000000)⟩, ⟨169, true, (297789/1000000)⟩, ⟨145, true, (41509/125000)⟩, ⟨378, true, (4443/12500)⟩, ⟨139, true, (36671/100000)⟩, ⟨138, true, (410259/1000000)⟩, ⟨349, true, (449717/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨237, true, (123499/1000000)⟩, ⟨123, true, (114523/1000000)⟩, ⟨169, true, (297789/1000000)⟩, ⟨145, true, (41509/125000)⟩, ⟨378, true, (4443/12500)⟩, ⟨139, true, (36671/100000)⟩, ⟨138, true, (410259/1000000)⟩, ⟨349, true, (449717/1000000)⟩, ⟨347, true, (194309/500000)⟩, ⟨134, true, (24129/50000)⟩, ⟨125, true, (39521/100000)⟩, ⟨124, true, (135197/250000)⟩, ⟨69, true, (77067/200000)⟩, ⟨15, true, (1771/6250)⟩, ⟨39, true, (536151/1000000)⟩, ⟨38, true, (188239/500000)⟩, ⟨457, true, (18259/125000)⟩, ⟨347, false, (256581/500000)⟩, ⟨37, true, (350151/1000000)⟩, ⟨478, true, (27583/250000)⟩, ⟨467, true, (186799/1000000)⟩, ⟨146, true, (61683/250000)⟩, ⟨368, true, (131183/1000000)⟩, ⟨135, false, (869191/1000000)⟩, ⟨145, false, (8121/15625)⟩, ⟨134, false, (668093/1000000)⟩, ⟨13, true, (141263/500000)⟩, ⟨357, true, (52303/250000)⟩, ⟨24, true, (209949/500000)⟩, ⟨267, true, (132433/1000000)⟩, ⟨58, true, (189279/500000)⟩, ⟨46, true, (19039/125000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 28, 31, 32, 34, 35, 36, 37, 38, 39, 45, 52, 53, 54, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 46, [15, 48, 14, 22, 32], ⟨36, true, (6107/40000)⟩⟩, ⟨.polynomial 1, [10, 47, 52, 4, 35], ⟨148, true, (40271/250000)⟩⟩, ⟨.polynomial 48, [28, 5, 15, 11, 25], ⟨14, true, (265261/1000000)⟩⟩, ⟨.polynomial 85, [0, 46, 16, 48, 27], ⟨17, true, (98167/1000000)⟩⟩, ⟨.polynomial 4, [15, 47, 14, 49, 28], ⟨127, true, (83741/500000)⟩⟩, ⟨.polynomial 5, [14, 48, 55, 50, 29], ⟨137, true, (90563/500000)⟩⟩, ⟨.polynomial 84, [0, 25, 10, 51, 23], ⟨178, true, (103359/1000000)⟩⟩, ⟨.polynomial 6, [22, 53, 37, 58, 40], ⟨48, true, (9331/62500)⟩⟩]
def state83 : List Endpoint := [⟨48, true, (9331/62500)⟩, ⟨178, true, (103359/1000000)⟩, ⟨137, true, (90563/500000)⟩, ⟨127, true, (83741/500000)⟩, ⟨17, true, (98167/1000000)⟩, ⟨14, true, (265261/1000000)⟩, ⟨148, true, (40271/250000)⟩, ⟨36, true, (6107/40000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 11, [10, 63, 56, 19, 13, 60, 43], ⟨136, true, (63943/500000)⟩⟩, ⟨.polynomial 69, [28, 63, 13, 61, 60, 38, 26], ⟨268, true, (27103/250000)⟩⟩, ⟨.polynomial 70, [38, 59, 62, 28, 41, 10, 27], ⟨26, true, (176211/1000000)⟩⟩, ⟨.polynomial 50, [55, 25, 68, 18, 3, 59, 43], ⟨46, true, (153/1000)⟩⟩, ⟨.polynomial 79, [66, 57, 61, 23, 12, 33, 37], ⟨267, true, (133833/1000000)⟩⟩, ⟨.polynomial 54, [76, 57, 66, 1, 28, 65, 50], ⟨346, true, (109039/1000000)⟩⟩, ⟨.polynomial 12, [75, 59, 27, 22, 40, 30, 37], ⟨47, true, (230843/1000000)⟩⟩, ⟨.polynomial 55, [23, 57, 62, 18, 22, 58, 38], ⟨479, true, (31307/250000)⟩⟩]
def state84 : List Endpoint := [⟨479, true, (31307/250000)⟩, ⟨47, true, (230843/1000000)⟩, ⟨346, true, (109039/1000000)⟩, ⟨267, true, (133833/1000000)⟩, ⟨46, true, (153/1000)⟩, ⟨26, true, (176211/1000000)⟩, ⟨268, true, (27103/250000)⟩, ⟨136, true, (63943/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 89, [14, 43, 22, 32, 67, 59, 41], ⟨578, true, (2392/15625)⟩⟩, ⟨.polynomial 90, [6, 74, 7], ⟨28, true, (377623/1000000)⟩⟩, ⟨.polynomial 60, [17, 75, 40], ⟨38, true, (188429/500000)⟩⟩, ⟨.polynomial 86, [79, 15, 62], ⟨15, true, (284167/1000000)⟩⟩, ⟨.polynomial 81, [72, 7, 40], ⟨247, true, (6463/15625)⟩⟩, ⟨.polynomial 72, [7, 12, 42], ⟨134, true, (483657/1000000)⟩⟩, ⟨.polynomial 61, [8, 71, 42], ⟨347, true, (194419/500000)⟩⟩, ⟨.polynomial 62, [68, 7, 63], ⟨149, true, (77807/250000)⟩⟩]
def state85 : List Endpoint := [⟨149, true, (77807/250000)⟩, ⟨347, true, (194419/500000)⟩, ⟨134, true, (483657/1000000)⟩, ⟨247, true, (6463/15625)⟩, ⟨15, true, (284167/1000000)⟩, ⟨38, true, (188429/500000)⟩, ⟨28, true, (377623/1000000)⟩, ⟨578, true, (2392/15625)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨149, true, (77807/250000)⟩, ⟨347, true, (194419/500000)⟩, ⟨134, true, (483657/1000000)⟩, ⟨247, true, (6463/15625)⟩, ⟨15, true, (284167/1000000)⟩, ⟨38, true, (188429/500000)⟩, ⟨28, true, (377623/1000000)⟩, ⟨578, true, (2392/15625)⟩, ⟨47, true, (230843/1000000)⟩, ⟨346, true, (109039/1000000)⟩, ⟨46, true, (153/1000)⟩, ⟨26, true, (176211/1000000)⟩, ⟨268, true, (27103/250000)⟩, ⟨48, true, (9331/62500)⟩, ⟨178, true, (103359/1000000)⟩, ⟨127, true, (83741/500000)⟩, ⟨17, true, (98167/1000000)⟩, ⟨14, true, (265261/1000000)⟩, ⟨148, true, (40271/250000)⟩, ⟨36, true, (6107/40000)⟩, ⟨123, true, (114523/1000000)⟩, ⟨145, true, (41509/125000)⟩, ⟨124, true, (135197/250000)⟩, ⟨69, true, (77067/200000)⟩, ⟨39, true, (536151/1000000)⟩, ⟨457, true, (18259/125000)⟩, ⟨347, false, (256581/500000)⟩, ⟨478, true, (27583/250000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 25, 27, 35, 36, 38, 40, 41, 43, 60, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 86, 87] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 91, [34, 7, 14], ⟨158, true, (349447/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (284167/1000000)⟩⟩, ⟨.polynomial 29, [23], ⟨134, false, (83491/125000)⟩⟩, ⟨.polynomial 29, [5], ⟨145, false, (516343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [34, 46, 14, 15, 9, 47, 45], ⟨368, true, (131259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [34, 17, 51, 16, 22, 27, 23], ⟨146, true, (248869/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [35, 18, 52, 17, 14, 9, 33], ⟨467, true, (188069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [35, 2, 53, 26, 11, 47, 6], ⟨156, true, (171233/500000)⟩⟩]
def state86 : List Endpoint := [⟨156, true, (171233/500000)⟩, ⟨467, true, (188069/1000000)⟩, ⟨146, true, (248869/1000000)⟩, ⟨368, true, (131259/1000000)⟩, ⟨145, false, (516343/1000000)⟩, ⟨134, false, (83491/125000)⟩, ⟨13, true, (284167/1000000)⟩, ⟨158, true, (349447/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 1, 47, 17, 6, 25, 24], ⟨16, true, (24577/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [35, 2, 48, 18, 29, 31, 24], ⟨126, true, (203027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [36, 3, 49, 19, 7, 46], ⟨146, false, (77039/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [7, 45, 47, 36, 28, 15], ⟨17, true, (98959/1000000)⟩⟩]
def state87 : List Endpoint := [⟨17, true, (98959/1000000)⟩, ⟨146, false, (77039/200000)⟩, ⟨126, true, (203027/1000000)⟩, ⟨16, true, (24577/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-188429/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-284167/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-9331/62500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((83491/125000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-77807/250000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-24577/125000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-171233/500000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-98959/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-194419/500000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-248869/1000000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-203027/1000000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-77067/200000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-109039/1000000),[])]
def factor41 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-377623/1000000),[])]
def factor44 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-536151/1000000),[])]
def factor45 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((77039/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (188429/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((188429/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (284167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((284167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (9331/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((9331/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨134, false, (83491/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((83491/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (77807/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((77807/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (24577/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((24577/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (171233/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((171233/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (98959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((98959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (194419/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((194419/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (248869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((248869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (203027/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((203027/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (77067/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((77067/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation35.terms (by simpa [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (109039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((109039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (377623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((377623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (536151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((536151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (77039/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((77039/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((70939/500000),(410591/1000000)), ((66941/500000),(26617/50000)), ((274371/500000),(159783/200000)), ((133731/250000),(795449/1000000)), ((274371/500000),(159783/200000)), ((133731/250000),(167303/200000)), ((453103/1000000),(377811/500000)), ((140707/1000000),(113069/250000)), ((179183/1000000),(519201/1000000)), ((614361/1000000),(104493/125000)), ((168351/200000),1), ((2081/6250),(31657/55000)), ((66941/500000),(244939/500000)), ((415927/500000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(840381/1000000)), ((61449/125000),(863471/1000000)), ((529671/1000000),(220/251)), ((223857/500000),(220/251)), ((214093/1000000),(220/251)), ((31/251),(719071/1000000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((793461/1000000),1), ((293859/1000000),(31657/55000)), ((31/251),(558181/1000000)), ((710803/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(293859/1000000)⟩, ⟨1,5,true,(223857/500000)⟩, ⟨2,3,true,(215811/500000)⟩, ⟨3,12,false,(558181/1000000)⟩, ⟨4,2,false,(840381/1000000)⟩, ⟨4,3,true,(61449/125000)⟩, ⟨4,10,true,(793461/1000000)⟩, ⟨5,3,false,(863471/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(840381/1000000)), ((61449/125000),(863471/1000000)), ((529671/1000000),(220/251)), ((223857/500000),(220/251)), ((130557/500000),(836731/1000000)), ((129729/1000000),(673607/1000000)), ((131421/1000000),(577277/1000000)), ((261781/500000),(437029/500000)), ((793461/1000000),1), ((293859/1000000),(31657/55000)), ((31/251),(558181/1000000)), ((764361/1000000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(764361/1000000)⟩, ⟨7,7,true,(129729/1000000)⟩, ⟨8,6,false,(836731/1000000)⟩, ⟨9,6,true,(130557/500000)⟩, ⟨10,7,false,(673607/1000000)⟩, ⟨11,8,true,(131421/1000000)⟩, ⟨12,8,false,(577277/1000000)⟩, ⟨13,9,false,(437029/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(840381/1000000)), ((61449/125000),(863471/1000000)), ((529671/1000000),(220/251)), ((223857/500000),(220/251)), ((394671/1000000),(32137/40000)), ((129729/1000000),(483027/1000000)), ((33141/200000),(577277/1000000)), ((6831/12500),(437029/500000)), ((793461/1000000),1), ((293859/1000000),(31657/55000)), ((31/251),(558181/1000000)), ((764361/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(24969/40000)⟩, ⟨15,9,true,(6831/12500)⟩, ⟨16,7,false,(483027/1000000)⟩, ⟨17,8,true,(33141/200000)⟩, ⟨18,6,false,(32137/40000)⟩, ⟨19,6,true,(143539/500000)⟩, ⟨20,6,true,(73713/200000)⟩, ⟨21,6,true,(394671/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((129729/1000000),(470329/1000000)), ((1964/15625),(31657/55000)), ((529671/1000000),(836731/1000000)), ((61449/125000),(863471/1000000)), ((529671/1000000),(836731/1000000)), ((61449/125000),(869607/1000000)), ((394671/1000000),(32137/40000)), ((129729/1000000),(483027/1000000)), ((33141/200000),(577277/1000000)), ((6831/12500),(437029/500000)), ((793461/1000000),1), ((293859/1000000),(31657/55000)), ((1964/15625),(558181/1000000)), ((764361/1000000),1)]
def cutGroup3 : List Cut := [⟨22,5,true,(61449/125000)⟩, ⟨23,4,false,(840381/1000000)⟩, ⟨24,0,true,(129729/1000000)⟩, ⟨25,2,false,(836731/1000000)⟩, ⟨26,4,false,(836731/1000000)⟩, ⟨27,5,false,(869607/1000000)⟩, ⟨28,12,true,(1964/15625)⟩, ⟨29,1,true,(1964/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26159/200000),(2219/5000)), ((1964/15625),(555413/1000000)), ((133691/250000),(836731/1000000)), ((61449/125000),(836731/1000000)), ((133691/250000),(836731/1000000)), ((61449/125000),(869607/1000000)), ((213953/500000),(32137/40000)), ((129729/1000000),(483027/1000000)), ((33141/200000),(571693/1000000)), ((6831/12500),(437029/500000)), ((793461/1000000),1), ((293859/1000000),(31657/55000)), ((1964/15625),(558181/1000000)), ((764361/1000000),1)]
def cutGroup4 : List Cut := [⟨30,3,false,(836731/1000000)⟩, ⟨31,1,false,(555413/1000000)⟩, ⟨32,0,false,(2219/5000)⟩, ⟨32,4,true,(133691/250000)⟩, ⟨33,6,true,(213953/500000)⟩, ⟨34,8,false,(571693/1000000)⟩, ⟨35,2,true,(133691/250000)⟩, ⟨36,0,true,(26159/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((26159/200000),(2219/5000)), ((125877/1000000),(555413/1000000)), ((133691/250000),(820503/1000000)), ((518517/1000000),(410669/500000)), ((133691/250000),(836731/1000000)), ((61449/125000),(869607/1000000)), ((213953/500000),(32137/40000)), ((129729/1000000),(483027/1000000)), ((33141/200000),(571693/1000000)), ((6831/12500),(437029/500000)), ((205767/250000),1), ((318619/1000000),(31657/55000)), ((125877/1000000),(515749/1000000)), ((764361/1000000),1)]
def cutGroup5 : List Cut := [⟨37,1,true,(125877/1000000)⟩, ⟨0,11,true,(318619/1000000)⟩, ⟨3,12,false,(515749/1000000)⟩, ⟨38,12,true,(125877/1000000)⟩, ⟨4,2,false,(820503/1000000)⟩, ⟨4,3,true,(518517/1000000)⟩, ⟨4,10,true,(205767/250000)⟩, ⟨5,3,false,(410669/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((26159/200000),(2219/5000)), ((125877/1000000),(555413/1000000)), ((133691/250000),(820503/1000000)), ((518517/1000000),(410669/500000)), ((133691/250000),(836731/1000000)), ((61449/125000),(217293/250000)), ((213953/500000),(198327/250000)), ((33471/250000),(483027/1000000)), ((33141/200000),(564719/1000000)), ((589053/1000000),(854571/1000000)), ((205767/250000),1), ((318619/1000000),(31657/55000)), ((125877/1000000),(515749/1000000)), ((806209/1000000),1)]
def cutGroup6 : List Cut := [⟨6,13,true,(806209/1000000)⟩, ⟨39,5,false,(217293/250000)⟩, ⟨7,7,true,(33471/250000)⟩, ⟨40,6,false,(198327/250000)⟩, ⟨41,9,false,(217293/250000)⟩, ⟨12,8,false,(564719/1000000)⟩, ⟨13,9,false,(854571/1000000)⟩, ⟨15,9,true,(589053/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((33471/250000),(2219/5000)), ((125877/1000000),(555413/1000000)), ((133691/250000),(407503/500000)), ((518517/1000000),(410669/500000)), ((133691/250000),(820503/1000000)), ((518517/1000000),(217293/250000)), ((213953/500000),(153721/200000)), ((33471/250000),(228913/500000)), ((86679/500000),(547987/1000000)), ((589053/1000000),(854571/1000000)), ((205767/250000),1), ((318619/1000000),(31657/55000)), ((125877/1000000),(515749/1000000)), ((806209/1000000),1)]
def cutGroup7 : List Cut := [⟨16,7,false,(228913/500000)⟩, ⟨17,8,true,(86679/500000)⟩, ⟨18,6,false,(153721/200000)⟩, ⟨42,8,false,(547987/1000000)⟩, ⟨22,5,true,(518517/1000000)⟩, ⟨23,4,false,(820503/1000000)⟩, ⟨24,0,true,(33471/250000)⟩, ⟨25,2,false,(407503/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((33471/250000),(428023/1000000)), ((63597/500000),(271781/500000)), ((133691/250000),(407503/500000)), ((518517/1000000),(407503/500000)), ((33639/62500),(407503/500000)), ((518517/1000000),(108131/125000)), ((213953/500000),(153721/200000)), ((33471/250000),(228913/500000)), ((86679/500000),(547987/1000000)), ((589053/1000000),(854571/1000000)), ((205767/250000),1), ((318619/1000000),(31657/55000)), ((63597/500000),(515749/1000000)), ((806209/1000000),1)]
def cutGroup8 : List Cut := [⟨26,4,false,(407503/500000)⟩, ⟨27,5,false,(108131/125000)⟩, ⟨28,12,true,(63597/500000)⟩, ⟨29,1,true,(63597/500000)⟩, ⟨30,3,false,(407503/500000)⟩, ⟨31,1,false,(271781/500000)⟩, ⟨32,0,false,(428023/1000000)⟩, ⟨32,4,true,(33639/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((70939/500000),(428023/1000000)), ((643/5000),(271781/500000)), ((134881/250000),(407503/500000)), ((518517/1000000),(407503/500000)), ((33639/62500),(407503/500000)), ((518517/1000000),(108131/125000)), ((225077/500000),(153721/200000)), ((33471/250000),(228913/500000)), ((86679/500000),(547987/1000000)), ((589053/1000000),(854571/1000000)), ((205767/250000),1), ((2081/6250),(31657/55000)), ((63597/500000),(244939/500000)), ((806209/1000000),1)]
def cutGroup9 : List Cut := [⟨33,6,true,(225077/500000)⟩, ⟨35,2,true,(33639/62500)⟩, ⟨36,0,true,(135211/1000000)⟩, ⟨43,0,true,(70939/500000)⟩, ⟨37,1,true,(643/5000)⟩, ⟨0,11,true,(2081/6250)⟩, ⟨44,2,true,(134881/250000)⟩, ⟨3,12,false,(244939/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((70939/500000),(428023/1000000)), ((643/5000),(271781/500000)), ((134881/250000),(807073/1000000)), ((133731/250000),(795449/1000000)), ((33639/62500),(407503/500000)), ((518517/1000000),(167303/200000)), ((225077/500000),(153721/200000)), ((8567/62500),(228913/500000)), ((86679/500000),(547987/1000000)), ((589053/1000000),(854571/1000000)), ((168351/200000),1), ((2081/6250),(31657/55000)), ((643/5000),(244939/500000)), ((415927/500000),1)]
def cutGroup10 : List Cut := [⟨38,12,true,(643/5000)⟩, ⟨4,2,false,(807073/1000000)⟩, ⟨4,3,true,(133731/250000)⟩, ⟨4,10,true,(168351/200000)⟩, ⟨5,3,false,(795449/1000000)⟩, ⟨6,5,false,(167303/200000)⟩, ⟨6,13,true,(415927/500000)⟩, ⟨7,7,true,(8567/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((70939/500000),(428023/1000000)), ((643/5000),(271781/500000)), ((134881/250000),(807073/1000000)), ((133731/250000),(795449/1000000)), ((33639/62500),(407503/500000)), ((518517/1000000),(167303/200000)), ((225077/500000),(377811/500000)), ((140707/1000000),(113069/250000)), ((179183/1000000),(519201/1000000)), ((614361/1000000),(104493/125000)), ((168351/200000),1), ((2081/6250),(31657/55000)), ((643/5000),(244939/500000)), ((415927/500000),1)]
def cutGroup11 : List Cut := [⟨13,9,false,(104493/125000)⟩, ⟨45,8,false,(529611/1000000)⟩, ⟨46,7,true,(140707/1000000)⟩, ⟨15,9,true,(614361/1000000)⟩, ⟨16,7,false,(113069/250000)⟩, ⟨17,8,true,(179183/1000000)⟩, ⟨18,6,false,(377811/500000)⟩, ⟨42,8,false,(519201/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((70939/500000),(410591/1000000)), ((66941/500000),(26617/50000)), ((134881/250000),(159783/200000)), ((133731/250000),(795449/1000000)), ((33639/62500),(159783/200000)), ((133731/250000),(167303/200000)), ((225077/500000),(377811/500000)), ((140707/1000000),(113069/250000)), ((179183/1000000),(519201/1000000)), ((614361/1000000),(104493/125000)), ((168351/200000),1), ((2081/6250),(31657/55000)), ((66941/500000),(244939/500000)), ((415927/500000),1)]
def cutGroup12 : List Cut := [⟨22,5,true,(133731/250000)⟩, ⟨23,4,false,(807073/1000000)⟩, ⟨25,2,false,(159783/200000)⟩, ⟨26,4,false,(159783/200000)⟩, ⟨28,12,true,(66941/500000)⟩, ⟨29,1,true,(66941/500000)⟩, ⟨31,1,false,(26617/50000)⟩, ⟨32,0,false,(410591/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨32,4,true,(274371/500000)⟩, ⟨33,6,true,(453103/1000000)⟩, ⟨35,2,true,(274371/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (2,7,5) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((29574361987/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-185388084493/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1975670771/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-40143261021/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-944471204151/11000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-225607507367/1000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-344841013/40000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6325561377/200000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((36631149683/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-38893454051/200000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-29541/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-28680930649/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5623254303/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5208523911/85937500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((1297485537/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨149, false, (116269/250000)⟩, ⟨145, false, (116269/250000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (158400922953/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨349, false, (39062898607/50000000000)⟩, ⟨347, false, (671191754543/1000000000000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨125, false, (6042671889/8000000000)⟩, ⟨249, false, (433059/500000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨59, false, (285339724013/500000000000)⟩, ⟨15, false, (110991183771/200000000000)⟩, ⟨49, false, (201375053857/250000000000)⟩, ⟨14, false, (694637/1000000)⟩, ⟨45, false, (160610287967/250000000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨36, false, (177593878143/500000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨34, false, (71805982907/100000000000)⟩, ⟨29, false, (131578894091/250000000000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨25, false, (25671731833/40000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (617758486911/2200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨349, true, (166292334889/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (133731/250000)⟩, ⟨345, true, (40217/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨125, true, (4447507133/12500000000)⟩, ⟨249, true, (25733674033/62500000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133731/250000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (50094595827/137500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (28194017093/100000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (185388084493/1000000000000)⟩, ⟨35, true, (274371/500000)⟩, ⟨34, true, (89389712033/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4818537677/25000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (116269/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((116269/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (116269/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((116269/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (158400922953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((158400922953/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (225629/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((225629/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (159783/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((159783/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (39062898607/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((39062898607/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (671191754543/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((671191754543/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (225629/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((225629/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (63703257139/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((63703257139/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6042671889/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6042671889/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (433059/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((433059/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (207754250447/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((207754250447/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (285339724013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((285339724013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (110991183771/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((110991183771/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (201375053857/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((201375053857/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (694637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((694637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (160610287967/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((160610287967/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1193290206917/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1193290206917/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (177593878143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((177593878143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (159783/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((159783/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (71805982907/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((71805982907/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (131578894091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((131578894091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (274132216683/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((274132216683/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (25671731833/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((25671731833/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (15386657693/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((15386657693/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (617758486911/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-617758486911/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (274371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-274371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (166292334889/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-166292334889/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (133731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-133731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (40217/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-40217/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4447507133/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4447507133/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (25733674033/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-25733674033/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (133731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-133731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10224527313/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10224527313/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (50094595827/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-50094595827/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (28194017093/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-28194017093/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (185388084493/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-185388084493/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (274371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-274371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (89389712033/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-89389712033/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (4818537677/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-4818537677/25000000000))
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
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (1,[126, 38]), (-1,[236, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (1,[146, 28]), (-1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 2 6 8
def clause : Clause := [[(-1,[26, 478]), (-1,[268, 47]), (-1,[68, 247]), (1,[28, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(-1,[23, 367]), (1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(1,[46, 138]), (-1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 1 0 3 6 7
def clause : Clause := [[(-1,[36, 147]), (-1,[367, 14]), (1,[67, 134]), (-1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (1,[789, 135]), (-1,[389, 157]), (-1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (1,[469, 28]), (-1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 1 3 4 6 7
def clause : Clause := [[(-1,[346, 127]), (-1,[467, 123]), (-1,[367, 124]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(-1,[236, 467]), (-1,[246, 367]), (1,[267, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [[(-1,[26, 148]), (-1,[268, 14]), (-1,[68, 124]), (1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [[(-1,[145, 679]), (-1,[157, 469]), (-1,[147, 569]), (1,[457, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C125

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    signed_clause hs C125.terms (by
      have h := p.upper_area.2
      norm_num [C125.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 67, 41], ⟨39, true, (92847/250000)⟩⟩, ⟨.polynomial 1, [4, 42, 29], ⟨137, false, (111901/250000)⟩⟩, ⟨.polynomial 2, [85, 75, 82, 79, 27], ⟨13, true, (23989/200000)⟩⟩, ⟨.polynomial 3, [83, 74, 82, 76, 28], ⟨18, true, (174079/1000000)⟩⟩, ⟨.polynomial 4, [87, 64, 84, 69, 30], ⟨123, true, (47441/500000)⟩⟩, ⟨.polynomial 5, [88, 47, 4, 69, 25], ⟨239, true, (15199/125000)⟩⟩, ⟨.polynomial 6, [83, 54, 81, 58, 28], ⟨358, true, (149201/1000000)⟩⟩, ⟨.polynomial 7, [58, 49, 57, 52, 14], ⟨136, true, (12111/125000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (12111/125000)⟩, ⟨358, true, (149201/1000000)⟩, ⟨239, true, (15199/125000)⟩, ⟨123, true, (47441/500000)⟩, ⟨18, true, (174079/1000000)⟩, ⟨13, true, (23989/200000)⟩, ⟨137, false, (111901/250000)⟩, ⟨39, true, (92847/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 47, 56, 48, 17], ⟨148, true, (83871/500000)⟩⟩, ⟨.polynomial 9, [86, 47, 79, 61, 27], ⟨359, true, (166763/1000000)⟩⟩, ⟨.polynomial 10, [87, 43, 82, 56, 25], ⟨357, true, (183917/1000000)⟩⟩, ⟨.polynomial 11, [82, 49, 81, 50, 29], ⟨589, true, (93127/1000000)⟩⟩, ⟨.polynomial 12, [84, 44, 83, 45, 27], ⟨578, true, (10811/100000)⟩⟩, ⟨.polynomial 13, [93, 53, 86, 73, 24], ⟨14, true, (115969/500000)⟩⟩, ⟨.polynomial 14, [0, 47, 87, 51, 15], ⟨17, true, (10217/100000)⟩⟩, ⟨.polynomial 15, [75, 48, 70, 52, 16], ⟨127, true, (35623/200000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (35623/200000)⟩, ⟨17, true, (10217/100000)⟩, ⟨14, true, (115969/500000)⟩, ⟨578, true, (10811/100000)⟩, ⟨589, true, (93127/1000000)⟩, ⟨357, true, (183917/1000000)⟩, ⟨359, true, (166763/1000000)⟩, ⟨148, true, (83871/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 49, 62, 53, 17], ⟨137, true, (216697/1000000)⟩⟩, ⟨.polynomial 17, [66, 50, 6, 54, 15], ⟨457, true, (96181/1000000)⟩⟩, ⟨.polynomial 18, [93, 57, 89, 66, 23], ⟨48, true, (132583/1000000)⟩⟩, ⟨.polynomial 19, [52, 97, 56, 96, 1, 16, 20], ⟨37, true, (51509/250000)⟩⟩, ⟨.polynomial 20, [72, 5, 60, 0, 71, 92, 26], ⟨47, true, (159937/1000000)⟩⟩, ⟨.polynomial 21, [86, 90, 80, 96, 85, 2, 45], ⟨346, true, (94149/1000000)⟩⟩, ⟨.polynomial 22, [17, 91, 14, 101, 86, 18, 41], ⟨126, true, (5997/62500)⟩⟩, ⟨.polynomial 23, [83, 92, 0, 4, 82, 19, 47], ⟨146, true, (31563/200000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (31563/200000)⟩, ⟨126, true, (5997/62500)⟩, ⟨346, true, (94149/1000000)⟩, ⟨47, true, (159937/1000000)⟩, ⟨37, true, (51509/250000)⟩, ⟨48, true, (132583/1000000)⟩, ⟨457, true, (96181/1000000)⟩, ⟨137, true, (216697/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 106, 92, 89, 23, 83, 36], ⟨36, true, (99793/1000000)⟩⟩, ⟨.polynomial 25, [94, 81, 91, 84, 93, 82, 51], ⟨689, true, (36633/250000)⟩⟩, ⟨.polynomial 26, [55, 91, 68, 86, 71, 85, 38], ⟨136, true, (117353/1000000)⟩⟩, ⟨.polynomial 27, [87, 71, 3, 90, 86, 10, 35], ⟨126, true, (126011/1000000)⟩⟩, ⟨.polynomial 28, [81, 27, 97, 22, 107, 70, 30], ⟨26, true, (104049/1000000)⟩⟩, ⟨.polynomial 29, [65, 28, 98, 76, 10, 71, 31], ⟨46, true, (112753/1000000)⟩⟩, ⟨.polynomial 30, [70, 71, 63, 77, 67, 20, 33], ⟨457, true, (22849/200000)⟩⟩, ⟨.polynomial 31, [72, 17, 98, 82, 30, 68, 31], ⟨37, true, (56903/250000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (56903/250000)⟩, ⟨457, true, (22849/200000)⟩, ⟨46, true, (112753/1000000)⟩, ⟨26, true, (104049/1000000)⟩, ⟨126, true, (126011/1000000)⟩, ⟨136, true, (117353/1000000)⟩, ⟨689, true, (36633/250000)⟩, ⟨36, true, (99793/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 83, 73, 72, 22, 69, 32], ⟨357, true, (39221/200000)⟩⟩, ⟨.polynomial 33, [4, 68, 86, 12, 102, 91, 57], ⟨467, true, (20263/200000)⟩⟩, ⟨.polynomial 34, [111, 71, 107, 83, 31, 3, 40], ⟨47, true, (178463/1000000)⟩⟩, ⟨.polynomial 35, [117, 68, 95, 107, 115, 4, 52], ⟨257, true, (24853/200000)⟩⟩, ⟨.polynomial 36, [75, 19, 29, 73, 84, 69, 45], ⟨178, true, (47287/500000)⟩⟩, ⟨.polynomial 37, [97, 106, 23, 90, 117, 73, 63], ⟨168, true, (129929/1000000)⟩⟩, ⟨.polynomial 38, [90, 107, 112, 81, 115, 74, 60], ⟨568, true, (13363/100000)⟩⟩, ⟨.polynomial 39, [91, 67, 79, 80, 90, 69, 45], ⟨479, true, (23631/200000)⟩⟩]
def state4 : List Endpoint := [⟨479, true, (23631/200000)⟩, ⟨568, true, (13363/100000)⟩, ⟨168, true, (129929/1000000)⟩, ⟨178, true, (47287/500000)⟩, ⟨257, true, (24853/200000)⟩, ⟨47, true, (178463/1000000)⟩, ⟨467, true, (20263/200000)⟩, ⟨357, true, (39221/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨479, true, (23631/200000)⟩, ⟨568, true, (13363/100000)⟩, ⟨168, true, (129929/1000000)⟩, ⟨178, true, (47287/500000)⟩, ⟨257, true, (24853/200000)⟩, ⟨47, true, (178463/1000000)⟩, ⟨467, true, (20263/200000)⟩, ⟨357, true, (39221/200000)⟩, ⟨37, true, (56903/250000)⟩, ⟨457, true, (22849/200000)⟩, ⟨46, true, (112753/1000000)⟩, ⟨26, true, (104049/1000000)⟩, ⟨126, true, (126011/1000000)⟩, ⟨136, true, (117353/1000000)⟩, ⟨689, true, (36633/250000)⟩, ⟨36, true, (99793/1000000)⟩, ⟨346, true, (94149/1000000)⟩, ⟨48, true, (132583/1000000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨127, true, (35623/200000)⟩, ⟨17, true, (10217/100000)⟩, ⟨14, true, (115969/500000)⟩, ⟨578, true, (10811/100000)⟩, ⟨589, true, (93127/1000000)⟩, ⟨148, true, (83871/500000)⟩, ⟨149, false, (116269/250000)⟩, ⟨145, false, (116269/250000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (158400922953/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨59, false, (285339724013/500000000000)⟩, ⟨15, false, (110991183771/200000000000)⟩, ⟨49, false, (201375053857/250000000000)⟩, ⟨14, false, (694637/1000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨34, false, (71805982907/100000000000)⟩, ⟨29, false, (131578894091/250000000000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133731/250000)⟩, ⟨345, true, (40217/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (25733674033/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133731/250000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (50094595827/137500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (28194017093/100000000000)⟩, ⟨35, true, (274371/500000)⟩, ⟨34, true, (89389712033/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4818537677/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 23, 24, 25, 26, 27, 28, 31, 40, 41, 42, 43, 44, 45, 46, 49, 50, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 88, 91, 92, 93, 94, 96, 99, 100, 101, 102, 104, 105, 107, 109, 110, 111, 112, 114, 117, 118, 120, 121, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [11, 10, 67], ⟨24, true, (154901/500000)⟩⟩, ⟨.polynomial 41, [12, 75, 65], ⟨28, true, (290049/1000000)⟩⟩, ⟨.polynomial 42, [17, 76, 60], ⟨38, true, (285793/1000000)⟩⟩, ⟨.polynomial 43, [11, 76, 59], ⟨39, true, (103403/250000)⟩⟩, ⟨.polynomial 44, [9, 77, 4], ⟨49, true, (194809/500000)⟩⟩, ⟨.polynomial 45, [82, 25, 54], ⟨15, true, (28817/100000)⟩⟩, ⟨.polynomial 46, [10, 25, 55], ⟨125, true, (19769/50000)⟩⟩, ⟨.polynomial 47, [23, 66, 13], ⟨347, true, (18029/62500)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (18029/62500)⟩, ⟨125, true, (19769/50000)⟩, ⟨15, true, (28817/100000)⟩, ⟨49, true, (194809/500000)⟩, ⟨39, true, (103403/250000)⟩, ⟨38, true, (285793/1000000)⟩, ⟨28, true, (290049/1000000)⟩, ⟨24, true, (154901/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [26, 64, 54], ⟨139, true, (402697/1000000)⟩⟩, ⟨.polynomial 49, [18, 62, 58], ⟨145, true, (60049/200000)⟩⟩, ⟨.polynomial 50, [63, 10, 56], ⟨149, true, (60831/200000)⟩⟩, ⟨.polynomial 51, [60, 33, 14], ⟨158, true, (73921/250000)⟩⟩, ⟨.polynomial 52, [6], ⟨13, true, (28817/100000)⟩⟩, ⟨.polynomial 53, [3], ⟨134, false, (139951/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 81, 24, 25, 11, 84, 75], ⟨368, true, (122131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [58, 79, 89, 26, 98, 54], ⟨36, false, (322639/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, false, (322639/1000000)⟩, ⟨368, true, (122131/1000000)⟩, ⟨134, false, (139951/200000)⟩, ⟨13, true, (28817/100000)⟩, ⟨158, true, (73921/250000)⟩, ⟨149, true, (60831/200000)⟩, ⟨145, true, (60049/200000)⟩, ⟨139, true, (402697/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 80, 90, 27, 94, 85, 71], ⟨456, true, (31719/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 81, 91, 28, 38, 85, 41], ⟨146, true, (31029/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [61, 82, 92, 29, 13, 84, 68], ⟨469, true, (103909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 4, 93, 34, 24, 11, 70], ⟨467, true, (145757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 5, 94, 35, 40, 38, 23], ⟨167, true, (117223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 70, 41, 98, 38, 76, 45], ⟨478, true, (56079/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [57, 69, 95, 99, 96, 23, 36], ⟨678, true, (13543/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 5, 35, 90, 56, 48], ⟨169, false, (222919/500000)⟩⟩]
def state7 : List Endpoint := [⟨169, false, (222919/500000)⟩, ⟨678, true, (13543/125000)⟩, ⟨478, true, (56079/500000)⟩, ⟨167, true, (117223/1000000)⟩, ⟨467, true, (145757/1000000)⟩, ⟨469, true, (103909/500000)⟩, ⟨146, true, (31029/125000)⟩, ⟨456, true, (31719/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 73, 42, 31, 107, 106, 105], ⟨27, true, (120053/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [56, 74, 43, 32, 12, 19], ⟨17, true, (27927/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [57, 75, 44, 33, 56, 55], ⟨378, false, (544923/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [55, 73, 83, 45, 90, 17, 81], ⟨457, true, (139283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [1, 5, 13, 87, 111, 3, 26], ⟨26, true, (33173/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [56, 43, 86, 14, 26, 25], ⟨36, true, (111729/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 79, 83, 2, 29, 112, 111], ⟨27, true, (78149/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 80, 84, 3, 111, 110, 18], ⟨37, true, (354151/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (354151/1000000)⟩, ⟨27, true, (78149/500000)⟩, ⟨36, true, (111729/1000000)⟩, ⟨26, true, (33173/250000)⟩, ⟨457, true, (139283/1000000)⟩, ⟨378, false, (544923/1000000)⟩, ⟨17, true, (27927/250000)⟩, ⟨27, true, (120053/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (354151/1000000)⟩, ⟨27, true, (78149/500000)⟩, ⟨36, true, (111729/1000000)⟩, ⟨26, true, (33173/250000)⟩, ⟨457, true, (139283/1000000)⟩, ⟨378, false, (544923/1000000)⟩, ⟨17, true, (27927/250000)⟩, ⟨169, false, (222919/500000)⟩, ⟨478, true, (56079/500000)⟩, ⟨167, true, (117223/1000000)⟩, ⟨467, true, (145757/1000000)⟩, ⟨469, true, (103909/500000)⟩, ⟨146, true, (31029/125000)⟩, ⟨456, true, (31719/200000)⟩, ⟨36, false, (322639/1000000)⟩, ⟨368, true, (122131/1000000)⟩, ⟨134, false, (139951/200000)⟩, ⟨13, true, (28817/100000)⟩, ⟨158, true, (73921/250000)⟩, ⟨149, true, (60831/200000)⟩, ⟨145, true, (60049/200000)⟩, ⟨139, true, (402697/1000000)⟩, ⟨125, true, (19769/50000)⟩, ⟨479, true, (23631/200000)⟩, ⟨568, true, (13363/100000)⟩, ⟨168, true, (129929/1000000)⟩, ⟨178, true, (47287/500000)⟩, ⟨257, true, (24853/200000)⟩, ⟨46, true, (112753/1000000)⟩, ⟨136, true, (117353/1000000)⟩, ⟨689, true, (36633/250000)⟩, ⟨346, true, (94149/1000000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨589, true, (93127/1000000)⟩, ⟨149, false, (116269/250000)⟩, ⟨145, false, (116269/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨49, false, (201375053857/250000000000)⟩, ⟨14, false, (694637/1000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨34, false, (71805982907/100000000000)⟩, ⟨29, false, (131578894091/250000000000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133731/250000)⟩, ⟨345, true, (40217/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133731/250000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (50094595827/137500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (274371/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 32, 33, 34, 35, 36, 42, 45, 46, 48, 50, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [35, 55, 57, 4, 70, 22], ⟨127, true, (18603/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [36, 56, 58, 5, 41, 17], ⟨347, false, (63767/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [36, 54, 25, 59, 58, 27, 32], ⟨678, true, (56543/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 54, 55, 12, 23, 16, 61], ⟨457, true, (149913/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 55, 56, 13, 22, 28, 37], ⟨578, true, (35957/250000)⟩⟩, ⟨.polynomial 54, [8, 33, 74], ⟨24, true, (67689/200000)⟩⟩, ⟨.polynomial 55, [9, 82, 73], ⟨28, true, (79673/250000)⟩⟩, ⟨.polynomial 56, [9, 83, 22], ⟨38, true, (16343/50000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (16343/50000)⟩, ⟨28, true, (79673/250000)⟩, ⟨24, true, (67689/200000)⟩, ⟨578, true, (35957/250000)⟩, ⟨457, true, (149913/1000000)⟩, ⟨678, true, (56543/500000)⟩, ⟨347, false, (63767/125000)⟩, ⟨127, true, (18603/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [8, 83, 68], ⟨39, true, (540151/1000000)⟩⟩, ⟨.polynomial 57, [88, 15, 64], ⟨15, true, (74427/250000)⟩⟩, ⟨.polynomial 58, [79, 78, 20], ⟨247, true, (331757/1000000)⟩⟩, ⟨.polynomial 59, [38, 10, 66], ⟨125, true, (80659/200000)⟩⟩, ⟨.polynomial 60, [43, 73, 23], ⟨349, true, (394967/1000000)⟩⟩, ⟨.polynomial 61, [42, 28, 38], ⟨138, true, (369413/1000000)⟩⟩, ⟨.polynomial 62, [76, 29, 11], ⟨378, true, (328217/1000000)⟩⟩, ⟨.polynomial 63, [30, 76, 45], ⟨389, true, (361663/1000000)⟩⟩]
def state10 : List Endpoint := [⟨389, true, (361663/1000000)⟩, ⟨378, true, (328217/1000000)⟩, ⟨138, true, (369413/1000000)⟩, ⟨349, true, (394967/1000000)⟩, ⟨125, true, (80659/200000)⟩, ⟨247, true, (331757/1000000)⟩, ⟨15, true, (74427/250000)⟩, ⟨39, true, (540151/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 64, [12, 73, 71], ⟨145, true, (335913/1000000)⟩⟩, ⟨.polynomial 65, [72, 12, 43], ⟨158, true, (165701/500000)⟩⟩, ⟨.polynomial 66, [100, 47, 35, 91, 32], ⟨123, true, (116891/1000000)⟩⟩, ⟨.polynomial 67, [101, 81, 19, 92, 33], ⟨237, true, (12889/100000)⟩⟩, ⟨.polynomial 5, [102, 81, 11, 93, 34], ⟨239, true, (22813/125000)⟩⟩, ⟨.polynomial 68, [13, 82, 12, 36, 57], ⟨36, true, (69831/500000)⟩⟩, ⟨.polynomial 69, [88, 8, 86, 85, 38], ⟨358, true, (89543/500000)⟩⟩, ⟨.polynomial 70, [88, 85, 54, 55, 21], ⟨136, true, (137511/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (137511/1000000)⟩, ⟨358, true, (89543/500000)⟩, ⟨36, true, (69831/500000)⟩, ⟨239, true, (22813/125000)⟩, ⟨237, true, (12889/100000)⟩, ⟨123, true, (116891/1000000)⟩, ⟨158, true, (165701/500000)⟩, ⟨145, true, (335913/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [89, 83, 88, 7, 64], ⟨148, true, (179471/1000000)⟩⟩, ⟨.polynomial 71, [89, 83, 12, 84, 65], ⟨489, true, (20113/200000)⟩⟩, ⟨.polynomial 72, [106, 9, 16, 92, 65], ⟨45, true, (305657/1000000)⟩⟩, ⟨.polynomial 73, [44, 10, 17, 92, 66], ⟨14, true, (160249/500000)⟩⟩, ⟨.polynomial 14, [0, 83, 18, 85, 63], ⟨17, true, (6181/50000)⟩⟩, ⟨.polynomial 15, [99, 84, 17, 86, 64], ⟨127, true, (187613/1000000)⟩⟩, ⟨.polynomial 74, [62, 38, 15, 87, 28], ⟨178, true, (53739/500000)⟩⟩, ⟨.polynomial 18, [23, 90, 109, 95, 69], ⟨48, true, (71223/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (71223/500000)⟩, ⟨178, true, (53739/500000)⟩, ⟨127, true, (187613/1000000)⟩, ⟨17, true, (6181/50000)⟩, ⟨14, true, (160249/500000)⟩, ⟨45, true, (305657/1000000)⟩, ⟨489, true, (20113/200000)⟩, ⟨148, true, (179471/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 75, [23, 90, 109, 19, 75], ⟨359, true, (199167/1000000)⟩⟩, ⟨.polynomial 20, [99, 4, 16, 33, 98, 112, 72], ⟨47, true, (242291/1000000)⟩⟩, ⟨.polynomial 76, [9, 34, 20, 0, 98, 5, 50], ⟨78, true, (23517/100000)⟩⟩, ⟨.polynomial 77, [108, 0, 97, 28, 15, 111, 80], ⟨267, true, (117063/1000000)⟩⟩, ⟨.polynomial 78, [44, 109, 21, 105, 100, 0, 34], ⟨268, true, (101623/1000000)⟩⟩, ⟨.polynomial 79, [93, 54, 113, 102, 5, 13, 74], ⟨46, true, (139327/1000000)⟩⟩, ⟨.polynomial 80, [32, 100, 107, 38, 0, 18, 36], ⟨26, true, (32293/200000)⟩⟩, ⟨.polynomial 27, [109, 101, 51, 19, 108, 71, 37], ⟨126, true, (199741/1000000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (199741/1000000)⟩, ⟨26, true, (32293/200000)⟩, ⟨46, true, (139327/1000000)⟩, ⟨268, true, (101623/1000000)⟩, ⟨267, true, (117063/1000000)⟩, ⟨78, true, (23517/100000)⟩, ⟨47, true, (242291/1000000)⟩, ⟨359, true, (199167/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨126, true, (199741/1000000)⟩, ⟨26, true, (32293/200000)⟩, ⟨268, true, (101623/1000000)⟩, ⟨47, true, (242291/1000000)⟩, ⟨359, true, (199167/1000000)⟩, ⟨48, true, (71223/500000)⟩, ⟨178, true, (53739/500000)⟩, ⟨127, true, (187613/1000000)⟩, ⟨17, true, (6181/50000)⟩, ⟨14, true, (160249/500000)⟩, ⟨45, true, (305657/1000000)⟩, ⟨489, true, (20113/200000)⟩, ⟨148, true, (179471/1000000)⟩, ⟨358, true, (89543/500000)⟩, ⟨36, true, (69831/500000)⟩, ⟨239, true, (22813/125000)⟩, ⟨237, true, (12889/100000)⟩, ⟨123, true, (116891/1000000)⟩, ⟨158, true, (165701/500000)⟩, ⟨145, true, (335913/1000000)⟩, ⟨389, true, (361663/1000000)⟩, ⟨378, true, (328217/1000000)⟩, ⟨349, true, (394967/1000000)⟩, ⟨247, true, (331757/1000000)⟩, ⟨15, true, (74427/250000)⟩, ⟨39, true, (540151/1000000)⟩, ⟨38, true, (16343/50000)⟩, ⟨24, true, (67689/200000)⟩, ⟨457, true, (149913/1000000)⟩, ⟨347, false, (63767/125000)⟩, ⟨37, true, (354151/1000000)⟩, ⟨27, true, (78149/500000)⟩, ⟨378, false, (544923/1000000)⟩, ⟨478, true, (56079/500000)⟩, ⟨469, true, (103909/500000)⟩, ⟨146, true, (31029/125000)⟩, ⟨368, true, (122131/1000000)⟩, ⟨134, false, (139951/200000)⟩, ⟨13, true, (28817/100000)⟩, ⟨149, true, (60831/200000)⟩, ⟨139, true, (402697/1000000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨149, false, (116269/250000)⟩, ⟨145, false, (116269/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨49, false, (201375053857/250000000000)⟩, ⟨14, false, (694637/1000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨34, false, (71805982907/100000000000)⟩, ⟨29, false, (131578894091/250000000000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133731/250000)⟩, ⟨345, true, (40217/200000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (133731/250000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (274371/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 34, 36, 38, 40, 41, 45, 48, 51, 52, 55, 56, 57, 59, 61, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [64, 25, 82, 22, 5, 69, 44], ⟨46, true, (36309/250000)⟩⟩, ⟨.polynomial 81, [86, 13, 14, 10, 27, 20, 38], ⟨58, true, (37967/100000)⟩⟩, ⟨.polynomial 82, [16, 67, 72, 11, 32, 37, 39], ⟨67, true, (46697/250000)⟩⟩, ⟨.polynomial 83, [33, 15, 24, 12, 29, 68, 40], ⟨78, true, (1423/5000)⟩⟩, ⟨.polynomial 84, [83, 69, 74, 80, 20, 39, 41], ⟨267, true, (16147/125000)⟩⟩, ⟨.polynomial 85, [84, 44, 74, 81, 20, 40, 42], ⟨269, true, (88129/500000)⟩⟩, ⟨.polynomial 32, [67, 79, 74, 25, 10, 71, 48], ⟨357, true, (42793/200000)⟩⟩, ⟨.polynomial 86, [94, 71, 85, 6, 33, 82, 64], ⟨346, true, (659/6250)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (659/6250)⟩, ⟨357, true, (42793/200000)⟩, ⟨269, true, (88129/500000)⟩, ⟨267, true, (16147/125000)⟩, ⟨78, true, (1423/5000)⟩, ⟨67, true, (46697/250000)⟩, ⟨58, true, (37967/100000)⟩, ⟨46, true, (36309/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [9, 41, 10, 11, 90, 31, 65], ⟨467, true, (36909/250000)⟩⟩, ⟨.polynomial 87, [30, 71, 29, 72, 77, 27, 56], ⟨789, true, (23777/200000)⟩⟩, ⟨.polynomial 35, [37, 73, 86, 94, 96, 38, 62], ⟨257, true, (136999/1000000)⟩⟩, ⟨.polynomial 38, [85, 93, 21, 47, 96, 75, 66], ⟨568, true, (149101/1000000)⟩⟩, ⟨.polynomial 88, [83, 94, 36, 48, 50, 0, 66], ⟨168, true, (163169/1000000)⟩⟩, ⟨.polynomial 89, [87, 0, 32, 49, 84, 77, 50], ⟨568, true, (178447/1000000)⟩⟩, ⟨.polynomial 90, [53, 50, 54, 78, 36, 1, 51], ⟨689, true, (198703/1000000)⟩⟩, ⟨.polynomial 39, [89, 75, 34, 83, 88, 76, 62], ⟨479, true, (6239/50000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (6239/50000)⟩, ⟨689, true, (198703/1000000)⟩, ⟨568, true, (178447/1000000)⟩, ⟨168, true, (163169/1000000)⟩, ⟨568, true, (149101/1000000)⟩, ⟨257, true, (136999/1000000)⟩, ⟨789, true, (23777/200000)⟩, ⟨467, true, (36909/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [17, 15, 91], ⟨24, true, (399701/1000000)⟩⟩, ⟨.polynomial 91, [31, 16, 9], ⟨34, true, (195169/500000)⟩⟩, ⟨.polynomial 42, [32, 100, 54], ⟨38, true, (354793/1000000)⟩⟩, ⟨.polynomial 44, [22, 100, 3], ⟨49, true, (460071/1000000)⟩⟩, ⟨.polynomial 45, [104, 28, 83], ⟨15, true, (15481/50000)⟩⟩, ⟨.polynomial 92, [18, 102, 80], ⟨69, true, (93197/250000)⟩⟩, ⟨.polynomial 93, [18, 103, 12], ⟨89, true, (99297/200000)⟩⟩, ⟨.polynomial 94, [98, 23, 58], ⟨124, true, (540973/1000000)⟩⟩]
def state16 : List Endpoint := [⟨124, true, (540973/1000000)⟩, ⟨89, true, (99297/200000)⟩, ⟨69, true, (93197/250000)⟩, ⟨15, true, (15481/50000)⟩, ⟨49, true, (460071/1000000)⟩, ⟨38, true, (354793/1000000)⟩, ⟨34, true, (195169/500000)⟩, ⟨24, true, (399701/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 95, [99, 19, 15], ⟨247, true, (92453/250000)⟩⟩, ⟨.polynomial 96, [100, 19, 59], ⟨249, true, (119269/250000)⟩⟩, ⟨.polynomial 46, [15, 33, 89], ⟨125, true, (104403/250000)⟩⟩, ⟨.polynomial 50, [92, 11, 87], ⟨149, true, (15539/50000)⟩⟩, ⟨.polynomial 97, [6, 84], ⟨269, true, (36199/200000)⟩⟩, ⟨.polynomial 52, [8], ⟨13, true, (15481/50000)⟩⟩, ⟨.polynomial 53, [49], ⟨134, false, (664087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 106, 30, 32, 12, 109, 103], ⟨368, true, (66279/500000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (66279/500000)⟩, ⟨134, false, (664087/1000000)⟩, ⟨13, true, (15481/50000)⟩, ⟨269, true, (36199/200000)⟩, ⟨149, true, (15539/50000)⟩, ⟨125, true, (104403/250000)⟩, ⟨249, true, (119269/250000)⟩, ⟨247, true, (92453/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨368, true, (66279/500000)⟩, ⟨134, false, (664087/1000000)⟩, ⟨13, true, (15481/50000)⟩, ⟨269, true, (36199/200000)⟩, ⟨149, true, (15539/50000)⟩, ⟨125, true, (104403/250000)⟩, ⟨249, true, (119269/250000)⟩, ⟨247, true, (92453/250000)⟩, ⟨124, true, (540973/1000000)⟩, ⟨89, true, (99297/200000)⟩, ⟨15, true, (15481/50000)⟩, ⟨49, true, (460071/1000000)⟩, ⟨38, true, (354793/1000000)⟩, ⟨34, true, (195169/500000)⟩, ⟨24, true, (399701/1000000)⟩, ⟨479, true, (6239/50000)⟩, ⟨689, true, (198703/1000000)⟩, ⟨568, true, (178447/1000000)⟩, ⟨168, true, (163169/1000000)⟩, ⟨257, true, (136999/1000000)⟩, ⟨346, true, (659/6250)⟩, ⟨357, true, (42793/200000)⟩, ⟨58, true, (37967/100000)⟩, ⟨46, true, (36309/250000)⟩, ⟨126, true, (199741/1000000)⟩, ⟨26, true, (32293/200000)⟩, ⟨268, true, (101623/1000000)⟩, ⟨47, true, (242291/1000000)⟩, ⟨178, true, (53739/500000)⟩, ⟨127, true, (187613/1000000)⟩, ⟨17, true, (6181/50000)⟩, ⟨14, true, (160249/500000)⟩, ⟨45, true, (305657/1000000)⟩, ⟨489, true, (20113/200000)⟩, ⟨148, true, (179471/1000000)⟩, ⟨36, true, (69831/500000)⟩, ⟨123, true, (116891/1000000)⟩, ⟨145, true, (335913/1000000)⟩, ⟨39, true, (540151/1000000)⟩, ⟨457, true, (149913/1000000)⟩, ⟨347, false, (63767/125000)⟩, ⟨27, true, (78149/500000)⟩, ⟨378, false, (544923/1000000)⟩, ⟨478, true, (56079/500000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨149, false, (116269/250000)⟩, ⟨145, false, (116269/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨49, false, (201375053857/250000000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133731/250000)⟩, ⟨345, true, (40217/200000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (274371/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 49, 51, 57, 60, 61, 63, 64, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [57, 26, 80, 25, 84, 55], ⟨36, false, (62651/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 27, 81, 26, 33, 76, 67], ⟨456, true, (1667/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 28, 82, 27, 33, 10, 36], ⟨146, true, (275677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 29, 83, 28, 30, 10, 46], ⟨467, true, (93383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [61, 30, 84, 29, 15, 10, 37], ⟨469, true, (244117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 5, 85, 40, 35, 49, 33], ⟨167, true, (130149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 3, 30, 80, 58, 51], ⟨169, false, (220943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [47, 3, 76, 27, 91, 21, 48], ⟨26, true, (32399/200000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (32399/200000)⟩, ⟨169, false, (220943/500000)⟩, ⟨167, true, (130149/1000000)⟩, ⟨469, true, (244117/1000000)⟩, ⟨467, true, (93383/500000)⟩, ⟨146, true, (275677/1000000)⟩, ⟨456, true, (1667/10000)⟩, ⟨36, false, (62651/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 4, 77, 28, 44, 16, 37], ⟨126, true, (10441/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 5, 78, 29, 81, 53], ⟨136, true, (35577/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 72, 54, 31, 81, 76, 44], ⟨478, true, (58079/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [58, 27, 79, 11, 23, 49], ⟨36, true, (151589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 74, 76, 51, 25, 95, 14], ⟨37, true, (373577/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [59, 75, 77, 52, 44, 23], ⟨17, true, (126003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [60, 76, 78, 53, 22, 19], ⟨127, true, (38337/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 77, 79, 54, 66, 16], ⟨347, false, (488733/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, false, (488733/1000000)⟩, ⟨127, true, (38337/200000)⟩, ⟨17, true, (126003/1000000)⟩, ⟨37, true, (373577/1000000)⟩, ⟨36, true, (151589/1000000)⟩, ⟨478, true, (58079/500000)⟩, ⟨136, true, (35577/250000)⟩, ⟨126, true, (10441/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [61, 76, 31, 80, 79, 34, 32], ⟨678, true, (132963/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 76, 77, 11, 54, 15, 82], ⟨457, true, (79817/500000)⟩⟩, ⟨.polynomial 54, [10, 41, 92], ⟨24, true, (400231/1000000)⟩⟩, ⟨.polynomial 56, [7, 99, 19], ⟨38, true, (377147/1000000)⟩⟩, ⟨.polynomial 0, [7, 99, 87], ⟨39, true, (559577/1000000)⟩⟩, ⟨.polynomial 57, [103, 7, 83], ⟨15, true, (312003/1000000)⟩⟩, ⟨.polynomial 98, [96, 13, 19], ⟨124, true, (577497/1000000)⟩⟩, ⟨.polynomial 99, [97, 26, 18], ⟨249, true, (16191/31250)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (16191/31250)⟩, ⟨124, true, (577497/1000000)⟩, ⟨15, true, (312003/1000000)⟩, ⟨39, true, (559577/1000000)⟩, ⟨38, true, (377147/1000000)⟩, ⟨24, true, (400231/1000000)⟩, ⟨457, true, (79817/500000)⟩, ⟨678, true, (132963/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨249, true, (16191/31250)⟩, ⟨124, true, (577497/1000000)⟩, ⟨15, true, (312003/1000000)⟩, ⟨39, true, (559577/1000000)⟩, ⟨38, true, (377147/1000000)⟩, ⟨24, true, (400231/1000000)⟩, ⟨457, true, (79817/500000)⟩, ⟨678, true, (132963/1000000)⟩, ⟨347, false, (488733/1000000)⟩, ⟨127, true, (38337/200000)⟩, ⟨37, true, (373577/1000000)⟩, ⟨478, true, (58079/500000)⟩, ⟨136, true, (35577/250000)⟩, ⟨469, true, (244117/1000000)⟩, ⟨467, true, (93383/500000)⟩, ⟨146, true, (275677/1000000)⟩, ⟨36, false, (62651/200000)⟩, ⟨368, true, (66279/500000)⟩, ⟨134, false, (664087/1000000)⟩, ⟨13, true, (15481/50000)⟩, ⟨269, true, (36199/200000)⟩, ⟨149, true, (15539/50000)⟩, ⟨89, true, (99297/200000)⟩, ⟨689, true, (198703/1000000)⟩, ⟨568, true, (178447/1000000)⟩, ⟨168, true, (163169/1000000)⟩, ⟨257, true, (136999/1000000)⟩, ⟨346, true, (659/6250)⟩, ⟨58, true, (37967/100000)⟩, ⟨148, true, (179471/1000000)⟩, ⟨378, false, (544923/1000000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨149, false, (116269/250000)⟩, ⟨145, false, (116269/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨49, false, (201375053857/250000000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133731/250000)⟩, ⟨345, true, (40217/200000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (274371/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 19, 20, 21, 23, 24, 25, 26, 27, 28, 33, 40, 41, 42, 43, 44, 46, 58, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [26, 9, 49], ⟨125, true, (105421/250000)⟩⟩, ⟨.polynomial 100, [28, 57, 15], ⟨347, true, (192603/500000)⟩⟩, ⟨.polynomial 60, [29, 57, 15], ⟨349, true, (442557/1000000)⟩⟩, ⟨.polynomial 61, [15, 20, 28], ⟨138, true, (87607/200000)⟩⟩, ⟨.polynomial 62, [60, 21, 11], ⟨378, true, (358521/1000000)⟩⟩, ⟨.polynomial 63, [22, 60, 28], ⟨389, true, (424261/1000000)⟩⟩, ⟨.polynomial 64, [12, 57, 55], ⟨145, true, (172817/500000)⟩⟩, ⟨.polynomial 66, [78, 19, 26, 71, 23], ⟨123, true, (134169/1000000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (134169/1000000)⟩, ⟨145, true, (172817/500000)⟩, ⟨389, true, (424261/1000000)⟩, ⟨378, true, (358521/1000000)⟩, ⟨138, true, (87607/200000)⟩, ⟨349, true, (442557/1000000)⟩, ⟨347, true, (192603/500000)⟩, ⟨125, true, (105421/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [79, 64, 18, 72, 24], ⟨237, true, (69259/500000)⟩⟩, ⟨.polynomial 5, [80, 64, 12, 73, 25], ⟨239, true, (96869/500000)⟩⟩, ⟨.polynomial 68, [14, 65, 13, 27, 44], ⟨36, true, (79167/500000)⟩⟩, ⟨.polynomial 69, [71, 7, 69, 68, 29], ⟨358, true, (209483/1000000)⟩⟩, ⟨.polynomial 70, [71, 68, 39, 43, 20], ⟨136, true, (7427/50000)⟩⟩, ⟨.polynomial 101, [78, 42, 14, 71, 31], ⟨248, true, (106007/1000000)⟩⟩, ⟨.polynomial 8, [73, 67, 72, 7, 52], ⟨148, true, (90737/500000)⟩⟩, ⟨.polynomial 71, [73, 67, 12, 68, 53], ⟨489, true, (110373/1000000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (110373/1000000)⟩, ⟨148, true, (90737/500000)⟩, ⟨248, true, (106007/1000000)⟩, ⟨136, true, (7427/50000)⟩, ⟨358, true, (209483/1000000)⟩, ⟨36, true, (79167/500000)⟩, ⟨239, true, (96869/500000)⟩, ⟨237, true, (69259/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [86, 9, 18, 76, 53], ⟨45, true, (78983/250000)⟩⟩, ⟨.polynomial 73, [36, 10, 19, 76, 54], ⟨14, true, (42857/125000)⟩⟩, ⟨.polynomial 14, [0, 67, 20, 69, 51], ⟨17, true, (2619/20000)⟩⟩, ⟨.polynomial 15, [20, 68, 18, 70, 52], ⟨127, true, (199803/1000000)⟩⟩, ⟨.polynomial 102, [77, 5, 16, 13, 38], ⟨158, true, (75587/200000)⟩⟩, ⟨.polynomial 103, [52, 6, 17, 72, 39], ⟨178, true, (120559/1000000)⟩⟩, ⟨.polynomial 18, [26, 75, 50, 80, 58], ⟨48, true, (38993/250000)⟩⟩, ⟨.polynomial 75, [26, 75, 91, 20, 64], ⟨359, true, (108947/500000)⟩⟩]
def state23 : List Endpoint := [⟨359, true, (108947/500000)⟩, ⟨48, true, (38993/250000)⟩, ⟨178, true, (120559/1000000)⟩, ⟨158, true, (75587/200000)⟩, ⟨127, true, (199803/1000000)⟩, ⟨17, true, (2619/20000)⟩, ⟨14, true, (42857/125000)⟩, ⟨45, true, (78983/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 104, [92, 8, 46, 76, 65], ⟨589, true, (1493/15625)⟩⟩, ⟨.polynomial 21, [90, 92, 86, 29, 89, 2, 69], ⟨346, true, (58413/500000)⟩⟩, ⟨.polynomial 105, [87, 48, 46, 3, 26, 93, 70], ⟨469, true, (245951/1000000)⟩⟩, ⟨.polynomial 106, [1, 7, 41, 19, 83, 28, 35], ⟨126, true, (208923/1000000)⟩⟩, ⟨.polynomial 107, [13, 92, 24, 89, 86, 0, 46], ⟨268, true, (23203/200000)⟩⟩, ⟨.polynomial 79, [79, 48, 96, 88, 6, 16, 64], ⟨46, true, (73703/500000)⟩⟩, ⟨.polynomial 80, [35, 86, 91, 40, 0, 21, 38], ⟨26, true, (5907/31250)⟩⟩, ⟨.polynomial 108, [81, 41, 98, 29, 8, 87, 61], ⟨46, true, (156117/1000000)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (156117/1000000)⟩, ⟨26, true, (5907/31250)⟩, ⟨46, true, (73703/500000)⟩, ⟨268, true, (23203/200000)⟩, ⟨126, true, (208923/1000000)⟩, ⟨469, true, (245951/1000000)⟩, ⟨346, true, (58413/500000)⟩, ⟨589, true, (1493/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [33, 88, 47, 23, 93, 63, 40], ⟨126, true, (114629/500000)⟩⟩, ⟨.polynomial 81, [103, 18, 21, 15, 37, 26, 51], ⟨58, true, (454397/1000000)⟩⟩, ⟨.polynomial 83, [44, 19, 29, 16, 38, 85, 52], ⟨78, true, (340001/1000000)⟩⟩, ⟨.polynomial 84, [99, 86, 91, 36, 26, 50, 53], ⟨267, true, (151399/1000000)⟩⟩, ⟨.polynomial 85, [100, 57, 91, 37, 26, 51, 54], ⟨269, true, (10241/50000)⟩⟩, ⟨.polynomial 86, [108, 87, 100, 5, 41, 98, 81], ⟨346, true, (116853/1000000)⟩⟩, ⟨.polynomial 34, [108, 89, 40, 36, 57, 44, 75], ⟨47, true, (276179/1000000)⟩⟩, ⟨.polynomial 109, [37, 87, 93, 32, 36, 88, 76], ⟨479, true, (8537/62500)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (8537/62500)⟩, ⟨47, true, (276179/1000000)⟩, ⟨346, true, (116853/1000000)⟩, ⟨269, true, (10241/50000)⟩, ⟨267, true, (151399/1000000)⟩, ⟨78, true, (340001/1000000)⟩, ⟨58, true, (454397/1000000)⟩, ⟨126, true, (114629/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨479, true, (8537/62500)⟩, ⟨47, true, (276179/1000000)⟩, ⟨346, true, (116853/1000000)⟩, ⟨269, true, (10241/50000)⟩, ⟨267, true, (151399/1000000)⟩, ⟨78, true, (340001/1000000)⟩, ⟨58, true, (454397/1000000)⟩, ⟨126, true, (114629/500000)⟩, ⟨46, true, (156117/1000000)⟩, ⟨26, true, (5907/31250)⟩, ⟨268, true, (23203/200000)⟩, ⟨469, true, (245951/1000000)⟩, ⟨589, true, (1493/15625)⟩, ⟨359, true, (108947/500000)⟩, ⟨178, true, (120559/1000000)⟩, ⟨158, true, (75587/200000)⟩, ⟨127, true, (199803/1000000)⟩, ⟨17, true, (2619/20000)⟩, ⟨14, true, (42857/125000)⟩, ⟨45, true, (78983/250000)⟩, ⟨489, true, (110373/1000000)⟩, ⟨148, true, (90737/500000)⟩, ⟨248, true, (106007/1000000)⟩, ⟨136, true, (7427/50000)⟩, ⟨36, true, (79167/500000)⟩, ⟨123, true, (134169/1000000)⟩, ⟨145, true, (172817/500000)⟩, ⟨389, true, (424261/1000000)⟩, ⟨378, true, (358521/1000000)⟩, ⟨347, true, (192603/500000)⟩, ⟨15, true, (312003/1000000)⟩, ⟨39, true, (559577/1000000)⟩, ⟨457, true, (79817/500000)⟩, ⟨347, false, (488733/1000000)⟩, ⟨37, true, (373577/1000000)⟩, ⟨478, true, (58079/500000)⟩, ⟨467, true, (93383/500000)⟩, ⟨146, true, (275677/1000000)⟩, ⟨368, true, (66279/500000)⟩, ⟨134, false, (664087/1000000)⟩, ⟨13, true, (15481/50000)⟩, ⟨568, true, (178447/1000000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨149, false, (116269/250000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨35, false, (159783/200000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨24, false, (15386657693/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10224527313/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 34, 35, 38, 42, 43, 46, 48, 50, 51, 54, 55, 57, 58, 59, 64, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 106, 107, 108, 109, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 87, [28, 56, 27, 57, 62, 15, 46], ⟨789, true, (33779/250000)⟩⟩, ⟨.polynomial 88, [66, 73, 31, 39, 41, 42, 52], ⟨168, true, (184803/1000000)⟩⟩, ⟨.polynomial 110, [61, 40, 44, 60, 31, 0, 41], ⟨678, true, (31221/200000)⟩⟩, ⟨.polynomial 40, [12, 11, 70], ⟨24, true, (438141/1000000)⟩⟩, ⟨.polynomial 91, [28, 12, 6], ⟨34, true, (53913/125000)⟩⟩, ⟨.polynomial 42, [29, 77, 43], ⟨38, true, (95973/250000)⟩⟩, ⟨.polynomial 44, [7, 77, 6], ⟨49, true, (505771/1000000)⟩⟩, ⟨.polynomial 45, [81, 24, 64], ⟨15, true, (6339/20000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (6339/20000)⟩, ⟨49, true, (505771/1000000)⟩, ⟨38, true, (95973/250000)⟩, ⟨34, true, (53913/125000)⟩, ⟨24, true, (438141/1000000)⟩, ⟨678, true, (31221/200000)⟩, ⟨168, true, (184803/1000000)⟩, ⟨789, true, (33779/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 93, [13, 79, 7], ⟨89, true, (568117/1000000)⟩⟩, ⟨.polynomial 94, [76, 16, 46], ⟨124, true, (119587/200000)⟩⟩, ⟨.polynomial 95, [77, 14, 46], ⟨247, true, (86233/200000)⟩⟩, ⟨.polynomial 96, [78, 14, 22], ⟨249, true, (543771/1000000)⟩⟩, ⟨.polynomial 111, [16, 22, 9], ⟨278, true, (423519/1000000)⟩⟩, ⟨.polynomial 112, [15, 36, 50], ⟨134, true, (54107/100000)⟩⟩, ⟨.polynomial 52, [6], ⟨13, true, (6339/20000)⟩⟩, ⟨.polynomial 53, [41], ⟨134, false, (327183/500000)⟩⟩]
def state27 : List Endpoint := [⟨134, false, (327183/500000)⟩, ⟨13, true, (6339/20000)⟩, ⟨134, true, (54107/100000)⟩, ⟨278, true, (423519/1000000)⟩, ⟨249, true, (543771/1000000)⟩, ⟨247, true, (86233/200000)⟩, ⟨124, true, (119587/200000)⟩, ⟨89, true, (568117/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [2], ⟨145, false, (45893/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 84, 25, 26, 11, 86, 83], ⟨368, true, (27391/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [70, 28, 90, 27, 93, 68], ⟨36, false, (297593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 29, 91, 28, 38, 87, 80], ⟨456, true, (2738/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 30, 92, 29, 38, 10, 41], ⟨146, true, (37093/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 31, 93, 30, 22, 10, 56], ⟨467, true, (212181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [74, 32, 94, 31, 15, 10, 42], ⟨469, true, (141637/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [75, 33, 95, 32, 28, 10], ⟨678, true, (39541/250000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (39541/250000)⟩, ⟨469, true, (141637/500000)⟩, ⟨467, true, (212181/1000000)⟩, ⟨146, true, (37093/125000)⟩, ⟨456, true, (2738/15625)⟩, ⟨36, false, (297593/1000000)⟩, ⟨368, true, (27391/200000)⟩, ⟨145, false, (45893/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨678, true, (39541/250000)⟩, ⟨469, true, (141637/500000)⟩, ⟨467, true, (212181/1000000)⟩, ⟨146, true, (37093/125000)⟩, ⟨456, true, (2738/15625)⟩, ⟨36, false, (297593/1000000)⟩, ⟨368, true, (27391/200000)⟩, ⟨145, false, (45893/100000)⟩, ⟨134, false, (327183/500000)⟩, ⟨13, true, (6339/20000)⟩, ⟨134, true, (54107/100000)⟩, ⟨124, true, (119587/200000)⟩, ⟨89, true, (568117/1000000)⟩, ⟨15, true, (6339/20000)⟩, ⟨34, true, (53913/125000)⟩, ⟨24, true, (438141/1000000)⟩, ⟨479, true, (8537/62500)⟩, ⟨346, true, (116853/1000000)⟩, ⟨269, true, (10241/50000)⟩, ⟨58, true, (454397/1000000)⟩, ⟨126, true, (114629/500000)⟩, ⟨46, true, (156117/1000000)⟩, ⟨589, true, (1493/15625)⟩, ⟨359, true, (108947/500000)⟩, ⟨178, true, (120559/1000000)⟩, ⟨127, true, (199803/1000000)⟩, ⟨17, true, (2619/20000)⟩, ⟨14, true, (42857/125000)⟩, ⟨248, true, (106007/1000000)⟩, ⟨136, true, (7427/50000)⟩, ⟨36, true, (79167/500000)⟩, ⟨123, true, (134169/1000000)⟩, ⟨145, true, (172817/500000)⟩, ⟨39, true, (559577/1000000)⟩, ⟨457, true, (79817/500000)⟩, ⟨347, false, (488733/1000000)⟩, ⟨37, true, (373577/1000000)⟩, ⟨137, true, (216697/1000000)⟩, ⟨149, false, (116269/250000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨129, false, (63703257139/125000000000)⟩, ⟨124, false, (207754250447/250000000000)⟩, ⟨38, false, (1193290206917/2200000000000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 24, 26, 27, 30, 31, 32, 36, 37, 38, 40, 41, 42, 46, 47, 48, 49, 50, 55, 56, 57, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [45, 6, 61, 30, 62, 23, 22], ⟨569, true, (5089/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 7, 62, 31, 27, 38, 25], ⟨167, true, (69833/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [46, 5, 22, 60, 45, 40], ⟨169, false, (440303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [11, 6, 32, 20, 11], ⟨136, false, (240769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [39, 6, 59, 21, 18, 40], ⟨36, true, (171391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 7, 60, 22, 36, 16, 30], ⟨126, true, (23811/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [41, 8, 61, 23, 16, 43], ⟨136, true, (154769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [42, 9, 62, 24, 15, 58], ⟨146, false, (175579/500000)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (175579/500000)⟩, ⟨136, true, (154769/1000000)⟩, ⟨126, true, (23811/100000)⟩, ⟨36, true, (171391/1000000)⟩, ⟨136, false, (240769/1000000)⟩, ⟨169, false, (440303/1000000)⟩, ⟨167, true, (69833/500000)⟩, ⟨569, true, (5089/31250)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [15, 57, 59, 42, 35, 21], ⟨17, true, (66853/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 58, 60, 43, 51, 17], ⟨347, false, (480603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 59, 61, 44, 20, 66], ⟨137, true, (44169/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [49, 59, 27, 62, 25, 20, 44], ⟨37, true, (194167/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 59, 60, 10, 44, 16, 64], ⟨457, true, (163729/1000000)⟩⟩, ⟨.polynomial 113, [8, 34, 30], ⟨34, true, (444361/1000000)⟩⟩, ⟨.polynomial 56, [9, 75, 20], ⟨38, true, (200673/500000)⟩⟩, ⟨.polynomial 57, [78, 6, 64], ⟨15, true, (159853/500000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (159853/500000)⟩, ⟨38, true, (200673/500000)⟩, ⟨34, true, (444361/1000000)⟩, ⟨457, true, (163729/1000000)⟩, ⟨37, true, (194167/500000)⟩, ⟨137, true, (44169/200000)⟩, ⟨347, false, (480603/1000000)⟩, ⟨17, true, (66853/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨15, true, (159853/500000)⟩, ⟨38, true, (200673/500000)⟩, ⟨34, true, (444361/1000000)⟩, ⟨457, true, (163729/1000000)⟩, ⟨37, true, (194167/500000)⟩, ⟨137, true, (44169/200000)⟩, ⟨347, false, (480603/1000000)⟩, ⟨146, false, (175579/500000)⟩, ⟨136, true, (154769/1000000)⟩, ⟨126, true, (23811/100000)⟩, ⟨136, false, (240769/1000000)⟩, ⟨169, false, (440303/1000000)⟩, ⟨167, true, (69833/500000)⟩, ⟨569, true, (5089/31250)⟩, ⟨678, true, (39541/250000)⟩, ⟨469, true, (141637/500000)⟩, ⟨467, true, (212181/1000000)⟩, ⟨146, true, (37093/125000)⟩, ⟨36, false, (297593/1000000)⟩, ⟨368, true, (27391/200000)⟩, ⟨145, false, (45893/100000)⟩, ⟨13, true, (6339/20000)⟩, ⟨89, true, (568117/1000000)⟩, ⟨24, true, (438141/1000000)⟩, ⟨346, true, (116853/1000000)⟩, ⟨269, true, (10241/50000)⟩, ⟨58, true, (454397/1000000)⟩, ⟨248, true, (106007/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (225629/500000)⟩, ⟨135, false, (159783/200000)⟩, ⟨345, false, (225629/500000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (274371/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 31, 33, 34, 35, 44, 55, 56, 57, 58, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 98, [43, 9, 17], ⟨124, true, (313927/500000)⟩⟩, ⟨.polynomial 99, [44, 26, 16], ⟨249, true, (290547/500000)⟩⟩, ⟨.polynomial 114, [26, 10, 19], ⟨134, true, (284183/500000)⟩⟩, ⟨.polynomial 100, [27, 43, 19], ⟨347, true, (211017/500000)⟩⟩, ⟨.polynomial 100, [10, 44, 20], ⟨346, false, (87711/500000)⟩⟩, ⟨.polynomial 62, [45, 24, 19], ⟨378, true, (388119/1000000)⟩⟩, ⟨.polynomial 64, [9, 43, 41], ⟨145, true, (349729/1000000)⟩⟩, ⟨.polynomial 115, [19, 41, 40], ⟨169, true, (162833/500000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (162833/500000)⟩, ⟨145, true, (349729/1000000)⟩, ⟨378, true, (388119/1000000)⟩, ⟨346, false, (87711/500000)⟩, ⟨347, true, (211017/500000)⟩, ⟨134, true, (284183/500000)⟩, ⟨249, true, (290547/500000)⟩, ⟨124, true, (313927/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 116, [56, 35, 31, 52, 40], ⟨234, true, (101531/1000000)⟩⟩, ⟨.polynomial 67, [57, 49, 13, 54, 27], ⟨237, true, (7521/50000)⟩⟩, ⟨.polynomial 70, [7, 50, 34, 15, 16], ⟨136, true, (81839/500000)⟩⟩, ⟨.polynomial 8, [8, 49, 53, 4, 42], ⟨148, true, (18921/100000)⟩⟩, ⟨.polynomial 117, [8, 50, 54, 15, 43], ⟨478, true, (1509/12500)⟩⟩, ⟨.polynomial 73, [34, 6, 13, 10, 43], ⟨14, true, (22887/62500)⟩⟩, ⟨.polynomial 16, [11, 49, 55, 51, 34], ⟨137, true, (28297/125000)⟩⟩, ⟨.polynomial 118, [60, 32, 58, 4, 10], ⟨126, true, (61023/250000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (61023/250000)⟩, ⟨137, true, (28297/125000)⟩, ⟨14, true, (22887/62500)⟩, ⟨478, true, (1509/12500)⟩, ⟨148, true, (18921/100000)⟩, ⟨136, true, (81839/500000)⟩, ⟨237, true, (7521/50000)⟩, ⟨234, true, (101531/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 119, [61, 32, 59, 56, 11], ⟨267, true, (161791/1000000)⟩⟩, ⟨.polynomial 120, [62, 9, 1, 56, 27], ⟨269, true, (55019/250000)⟩⟩, ⟨.polynomial 18, [19, 56, 44, 60, 47], ⟨48, true, (4409/25000)⟩⟩, ⟨.polynomial 21, [10, 65, 62, 20, 64, 0, 51], ⟨346, true, (63369/500000)⟩⟩, ⟨.polynomial 105, [63, 42, 2, 1, 18, 66, 52], ⟨469, true, (2923/10000)⟩⟩, ⟨.polynomial 78, [8, 66, 15, 64, 63, 4, 27], ⟨268, true, (129771/1000000)⟩⟩, ⟨.polynomial 79, [58, 43, 68, 19, 3, 11, 50], ⟨46, true, (4029/25000)⟩⟩, ⟨.polynomial 80, [46, 63, 66, 27, 0, 13, 29], ⟨26, true, (3287/15625)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (3287/15625)⟩, ⟨46, true, (4029/25000)⟩, ⟨268, true, (129771/1000000)⟩, ⟨469, true, (2923/10000)⟩, ⟨346, true, (63369/500000)⟩, ⟨48, true, (4409/25000)⟩, ⟨269, true, (55019/250000)⟩, ⟨267, true, (161791/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨26, true, (3287/15625)⟩, ⟨268, true, (129771/1000000)⟩, ⟨469, true, (2923/10000)⟩, ⟨346, true, (63369/500000)⟩, ⟨137, true, (28297/125000)⟩, ⟨14, true, (22887/62500)⟩, ⟨148, true, (18921/100000)⟩, ⟨136, true, (81839/500000)⟩, ⟨237, true, (7521/50000)⟩, ⟨145, true, (349729/1000000)⟩, ⟨134, true, (284183/500000)⟩, ⟨124, true, (313927/500000)⟩, ⟨34, true, (444361/1000000)⟩, ⟨457, true, (163729/1000000)⟩, ⟨347, false, (480603/1000000)⟩, ⟨146, false, (175579/500000)⟩, ⟨169, false, (440303/1000000)⟩, ⟨569, true, (5089/31250)⟩, ⟨467, true, (212181/1000000)⟩, ⟨146, true, (37093/125000)⟩, ⟨13, true, (6339/20000)⟩, ⟨28, false, (274132216683/550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 2, 3, 4, 9, 10, 12, 13, 14, 17, 21, 23, 26, 27, 30, 31, 35, 37, 40, 41, 45, 56, 57, 59, 61, 64, 67, 70, 71] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [11, 25, 19, 8, 26, 4, 14], ⟨126, true, (129087/500000)⟩⟩, ⟨.polynomial 121, [22, 16, 1, 7, 28, 12, 2], ⟨14, false, (11841/20000)⟩⟩, ⟨.polynomial 122, [14, 25, 12, 30, 22, 15, 0], ⟨357, true, (246731/1000000)⟩⟩, ⟨.polynomial 123, [12, 25, 26, 5, 27, 20, 19], ⟨457, true, (42501/250000)⟩⟩, ⟨.polynomial 94, [30, 3, 23], ⟨124, true, (323959/500000)⟩⟩, ⟨.polynomial 112, [8, 12, 24], ⟨134, true, (14679/25000)⟩⟩, ⟨.polynomial 47, [9, 31, 24], ⟨347, true, (431919/1000000)⟩⟩, ⟨.polynomial 124, [4, 11, 30], ⟨135, true, (566107/1000000)⟩⟩]
def state34 : List Endpoint := [⟨135, true, (566107/1000000)⟩, ⟨347, true, (431919/1000000)⟩, ⟨134, true, (14679/25000)⟩, ⟨124, true, (323959/500000)⟩, ⟨457, true, (42501/250000)⟩, ⟨357, true, (246731/1000000)⟩, ⟨14, false, (11841/20000)⟩, ⟨126, true, (129087/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [4, 32, 31], ⟨145, true, (89001/250000)⟩⟩, ⟨.polynomial 53, [0], ⟨134, false, (160999/250000)⟩⟩, ⟨.polynomial 53, [4], ⟨145, false, (10321/25000)⟩⟩, ⟨.polynomial 125, [3], ⟨345, false, (433893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [33, 13, 39, 12, 17, 7, 18], ⟨146, true, (320879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,7, false⟩, [3, 0, 20, 16, 6, 37], ⟨467, true, (233511/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [3, 37, 38, 10, 2, 4], ⟨347, false, (90319/200000)⟩⟩, ⟨.polynomial 100, [18, 40, 1], ⟨347, true, (453249/1000000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (453249/1000000)⟩, ⟨347, false, (90319/200000)⟩, ⟨467, true, (233511/1000000)⟩, ⟨146, true, (320879/1000000)⟩, ⟨345, false, (433893/1000000)⟩, ⟨145, false, (10321/25000)⟩, ⟨134, false, (160999/250000)⟩, ⟨145, true, (89001/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 0) (u := 1) (low := (453249/1000000)) (high := (90319/200000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmppp
