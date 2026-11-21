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

/-! The scalar contradiction of the CR/SH route Rpmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmm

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

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht5 (by rfl)
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (9,2,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (279/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (261241060287/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-261241060287/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,1,6⟩
def clause : Clause := [[(-1,[39, 169]), (-1,[19, 369]), (1,[69, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (-1,[157, 49]), (-1,[147, 59]), (1,[457, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(-1,[156, 79]), (-1,[167, 59]), (1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,5,7,8⟩
def clause : Clause := [[(1,[59, 789]), (-1,[79, 589]), (-1,[89, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 9 5 1 7 8
def clause : Clause := [[(-1,[157, 89]), (-1,[178, 59]), (1,[578, 19]), (-1,[158, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (0,6,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(-1,[18, 369]), (-1,[189, 36]), (1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,4,7,8)
def clause : Clause := [[(1,[347]), (-1,[378]), (1,[348]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (4,7,1,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(1,[19, 789]), (-1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 4 0 1 8 9
def clause : Clause := [[(-1,[18, 349]), (-1,[189, 34]), (1,[89, 134]), (-1,[19, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(-1,[346, 678]), (-1,[367, 468]), (1,[368, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 9 3 5 1 7
def clause : Clause := [[(-1,[135, 79]), (-1,[157, 39]), (-1,[137, 59]), (1,[357, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C75.terms (by
      have h := p.upper_area.2
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,6,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 54, 24], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [72, 64, 71, 69, 23], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [70, 59, 0, 63, 18], ⟨39, true, (59817/250000)⟩⟩, ⟨.polynomial 3, [52, 43, 50, 44, 12], ⟨148, true, (69757/500000)⟩⟩, ⟨.polynomial 4, [72, 45, 67, 54, 11], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [55, 37, 50, 44, 8], ⟨359, true, (105933/1000000)⟩⟩, ⟨.polynomial 6, [76, 43, 63, 58, 16], ⟨14, true, (127193/500000)⟩⟩, ⟨.polynomial 7, [56, 40, 52, 45, 10], ⟨137, true, (155083/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (155083/1000000)⟩, ⟨14, true, (127193/500000)⟩, ⟨359, true, (105933/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨39, true, (59817/250000)⟩, ⟨13, true, (54497/500000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 33, 63, 41, 7], ⟨578, true, (69917/500000)⟩⟩, ⟨.polynomial 9, [6, 46, 66, 55, 14], ⟨49, true, (5239/25000)⟩⟩, ⟨.polynomial 10, [7, 36, 67, 52, 15], ⟨69, true, (134351/1000000)⟩⟩, ⟨.polynomial 11, [61, 71, 52, 78, 56, 76, 19], ⟨56, true, (24727/250000)⟩⟩, ⟨.polynomial 12, [53, 66, 45, 2, 50, 73, 25], ⟨457, true, (12479/100000)⟩⟩, ⟨.polynomial 13, [47, 67, 41, 74, 46, 2, 26], ⟨567, true, (27163/250000)⟩⟩, ⟨.polynomial 14, [44, 12, 68, 59, 75, 6, 19], ⟨57, true, (106983/1000000)⟩⟩, ⟨.polynomial 15, [67, 57, 52, 68, 66, 63, 26], ⟨136, true, (52511/500000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (52511/500000)⟩, ⟨57, true, (106983/1000000)⟩, ⟨567, true, (27163/250000)⟩, ⟨457, true, (12479/100000)⟩, ⟨56, true, (24727/250000)⟩, ⟨69, true, (134351/1000000)⟩, ⟨49, true, (5239/25000)⟩, ⟨578, true, (69917/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [43, 13, 72, 60, 74, 58, 20], ⟨16, true, (107457/1000000)⟩⟩, ⟨.polynomial 17, [85, 54, 80, 63, 15, 56, 24], ⟨49, true, (10759/40000)⟩⟩, ⟨.polynomial 18, [66, 41, 60, 14, 64, 45, 24], ⟨469, true, (23503/250000)⟩⟩, ⟨.polynomial 19, [56, 75, 76, 55, 1, 46, 36], ⟨689, true, (102137/1000000)⟩⟩, ⟨.polynomial 20, [70, 47, 61, 63, 65, 56, 28], ⟨568, true, (24727/250000)⟩⟩, ⟨.polynomial 21, [89, 47, 84, 63, 19, 52, 28], ⟨69, true, (209769/1000000)⟩⟩, ⟨.polynomial 22, [90, 46, 67, 76, 20, 52, 38], ⟨379, true, (164631/1000000)⟩⟩, ⟨.polynomial 23, [73, 47, 64, 0, 72, 53, 30], ⟨479, true, (110769/1000000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (110769/1000000)⟩, ⟨379, true, (164631/1000000)⟩, ⟨69, true, (209769/1000000)⟩, ⟨568, true, (24727/250000)⟩, ⟨689, true, (102137/1000000)⟩, ⟨469, true, (23503/250000)⟩, ⟨49, true, (10759/40000)⟩, ⟨16, true, (107457/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 83, 57], ⟨15, true, (292983/1000000)⟩⟩, ⟨.polynomial 25, [13, 81, 4], ⟨58, true, (4544/15625)⟩⟩, ⟨.polynomial 26, [9, 82, 53], ⟨18, true, (293457/1000000)⟩⟩, ⟨.polynomial 27, [83, 5, 7], ⟨89, true, (202453/500000)⟩⟩, ⟨.polynomial 28, [76, 70, 9], ⟨349, true, (70003/250000)⟩⟩, ⟨.polynomial 29, [13, 72, 56], ⟨138, true, (145511/500000)⟩⟩, ⟨.polynomial 30, [22, 7, 54], ⟨139, true, (206357/500000)⟩⟩, ⟨.polynomial 31, [18, 69, 64], ⟨145, true, (31079/100000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (31079/100000)⟩, ⟨139, true, (206357/500000)⟩, ⟨138, true, (145511/500000)⟩, ⟨349, true, (70003/250000)⟩, ⟨89, true, (202453/500000)⟩, ⟨18, true, (293457/1000000)⟩, ⟨58, true, (4544/15625)⟩, ⟨15, true, (292983/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨145, true, (31079/100000)⟩, ⟨139, true, (206357/500000)⟩, ⟨138, true, (145511/500000)⟩, ⟨349, true, (70003/250000)⟩, ⟨89, true, (202453/500000)⟩, ⟨18, true, (293457/1000000)⟩, ⟨58, true, (4544/15625)⟩, ⟨15, true, (292983/1000000)⟩, ⟨479, true, (110769/1000000)⟩, ⟨379, true, (164631/1000000)⟩, ⟨69, true, (209769/1000000)⟩, ⟨689, true, (102137/1000000)⟩, ⟨49, true, (10759/40000)⟩, ⟨136, true, (52511/500000)⟩, ⟨57, true, (106983/1000000)⟩, ⟨567, true, (27163/250000)⟩, ⟨578, true, (69917/500000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨14, true, (127193/500000)⟩, ⟨359, true, (105933/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 44, 45, 46, 47, 48, 50, 51, 52, 53, 56, 57, 59, 60, 61, 62, 64, 65, 67, 68, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 86, 88, 89, 91, 96, 97, 98, 99, 100, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [51, 8, 41], ⟨149, true, (296769/1000000)⟩⟩, ⟨.polynomial 33, [49, 16, 45], ⟨156, true, (73663/250000)⟩⟩, ⟨.polynomial 34, [50, 18, 44], ⟨158, true, (162917/500000)⟩⟩, ⟨.polynomial 35, [1, 29], ⟨146, true, (129487/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (292983/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨134, false, (68921/100000)⟩⟩, ⟨.polynomial 38, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 39, [], ⟨459, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (68921/100000)⟩, ⟨13, true, (292983/1000000)⟩, ⟨146, true, (129487/1000000)⟩, ⟨158, true, (162917/500000)⟩, ⟨156, true, (73663/250000)⟩, ⟨149, true, (296769/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 67, 75, 77, 73, 26, 60], ⟨167, true, (99987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [50, 68, 76, 78, 73, 11, 9], ⟨169, true, (18503/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,3, true⟩, [44, 52, 72, 75, 50, 49], ⟨37, false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [45, 53, 73, 76, 46, 44], ⟨78, false, (132383/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [46, 54, 74, 77, 83, 72, 16], ⟨347, true, (312077/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [47, 55, 75, 78, 83, 70, 33], ⟨357, true, (287783/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [48, 56, 76, 79, 10, 43], ⟨137, false, (331013/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (331013/1000000)⟩, ⟨357, true, (287783/1000000)⟩, ⟨347, true, (312077/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, true, (18503/62500)⟩, ⟨167, true, (99987/1000000)⟩, ⟨159, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [49, 57, 77, 80, 84, 29, 70], ⟨367, true, (95579/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [50, 58, 78, 81, 37, 17, 69], ⟨457, true, (164391/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [51, 59, 79, 82, 83, 39, 67], ⟨478, true, (35723/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [52, 60, 80, 83, 31, 18], ⟨479, true, (30349/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [53, 61, 81, 84, 26, 17, 65], ⟨578, true, (2897/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [54, 62, 82, 85, 31, 10], ⟨679, true, (108537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [16, 18, 35, 80, 41, 74, 69], ⟨569, true, (95429/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [52, 66, 78, 36, 9, 74, 4], ⟨467, true, (130121/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (130121/1000000)⟩, ⟨569, true, (95429/1000000)⟩, ⟨679, true, (108537/1000000)⟩, ⟨578, true, (2897/15625)⟩, ⟨479, true, (30349/250000)⟩, ⟨478, true, (35723/250000)⟩, ⟨457, true, (164391/1000000)⟩, ⟨367, true, (95579/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 67, 79, 37, 27, 23, 73], ⟨469, true, (14567/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [53, 66, 34, 42, 20, 88], ⟨17, true, (25549/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [53, 37, 80, 81, 21, 31, 89], ⟨16, true, (141509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 75, 78, 9, 97, 96, 22], ⟨37, true, (162903/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [54, 76, 79, 10, 59, 22], ⟨347, false, (108387/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [55, 77, 80, 11, 89, 59], ⟨357, false, (286081/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [56, 78, 81, 12, 33, 49, 58], ⟨379, false, (403597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [57, 79, 82, 13, 83, 56], ⟨479, false, (368813/1000000)⟩⟩]
def state7 : List Endpoint := [⟨479, false, (368813/1000000)⟩, ⟨379, false, (403597/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨37, true, (162903/500000)⟩, ⟨16, true, (141509/500000)⟩, ⟨17, true, (25549/250000)⟩, ⟨469, true, (14567/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [58, 80, 83, 14, 81, 77, 55], ⟨789, false, (17441/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,9, true⟩, [58, 74, 13, 84, 25, 24], ⟨579, false, (41649/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 75, 14, 85, 84, 77, 45], ⟨678, true, (18899/200000)⟩⟩, ⟨.polynomial 41, [49, 9, 83], ⟨15, true, (302179/1000000)⟩⟩, ⟨.polynomial 42, [9, 98, 79], ⟨18, true, (234509/500000)⟩⟩, ⟨.polynomial 0, [11, 98, 78], ⟨19, true, (72049/250000)⟩⟩, ⟨.polynomial 43, [96, 21, 14], ⟨347, true, (3187/10000)⟩⟩, ⟨.polynomial 44, [97, 93, 14], ⟨349, true, (33167/100000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (33167/100000)⟩, ⟨347, true, (3187/10000)⟩, ⟨19, true, (72049/250000)⟩, ⟨18, true, (234509/500000)⟩, ⟨15, true, (302179/1000000)⟩, ⟨678, true, (18899/200000)⟩, ⟨579, false, (41649/200000)⟩, ⟨789, false, (17441/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨349, true, (33167/100000)⟩, ⟨347, true, (3187/10000)⟩, ⟨19, true, (72049/250000)⟩, ⟨18, true, (234509/500000)⟩, ⟨15, true, (302179/1000000)⟩, ⟨678, true, (18899/200000)⟩, ⟨579, false, (41649/200000)⟩, ⟨789, false, (17441/40000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨379, false, (403597/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨37, true, (162903/500000)⟩, ⟨16, true, (141509/500000)⟩, ⟨569, true, (95429/1000000)⟩, ⟨679, true, (108537/1000000)⟩, ⟨578, true, (2897/15625)⟩, ⟨479, true, (30349/250000)⟩, ⟨478, true, (35723/250000)⟩, ⟨457, true, (164391/1000000)⟩, ⟨367, true, (95579/1000000)⟩, ⟨137, false, (331013/1000000)⟩, ⟨357, true, (287783/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (68921/100000)⟩, ⟨13, true, (292983/1000000)⟩, ⟨139, true, (206357/500000)⟩, ⟨138, true, (145511/500000)⟩, ⟨89, true, (202453/500000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨14, true, (127193/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 33, 34, 35, 41, 42, 44, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 107, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [22, 32, 56], ⟨135, true, (267933/500000)⟩⟩, ⟨.polynomial 46, [21, 64, 6], ⟨378, true, (141537/500000)⟩⟩, ⟨.polynomial 47, [21, 61, 58], ⟨145, true, (350391/1000000)⟩⟩, ⟨.polynomial 48, [62, 20, 53], ⟨149, true, (76849/250000)⟩⟩, ⟨.polynomial 49, [60, 20, 55], ⟨158, true, (23213/62500)⟩⟩, ⟨.polynomial 50, [30, 55, 20], ⟨169, true, (75381/250000)⟩⟩, ⟨.polynomial 51, [80, 26, 18, 71, 17], ⟨36, true, (52901/500000)⟩⟩, ⟨.polynomial 52, [40, 68, 77, 4, 55], ⟨148, true, (87983/500000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (87983/500000)⟩, ⟨36, true, (52901/500000)⟩, ⟨169, true, (75381/250000)⟩, ⟨158, true, (23213/62500)⟩, ⟨149, true, (76849/250000)⟩, ⟨145, true, (350391/1000000)⟩, ⟨378, true, (141537/500000)⟩, ⟨135, true, (267933/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [81, 5, 12, 75, 50], ⟨45, true, (254323/1000000)⟩⟩, ⟨.polynomial 53, [37, 5, 11, 75, 49], ⟨14, true, (30869/100000)⟩⟩, ⟨.polynomial 7, [76, 66, 9, 69, 48], ⟨137, true, (19511/125000)⟩⟩, ⟨.polynomial 54, [23, 65, 79, 33, 20], ⟨57, true, (35347/250000)⟩⟩, ⟨.polynomial 55, [24, 62, 80, 1, 21], ⟨17, true, (111041/1000000)⟩⟩, ⟨.polynomial 55, [25, 63, 81, 2, 47], ⟨379, true, (181143/1000000)⟩⟩, ⟨.polynomial 56, [15, 70, 36, 73, 35], ⟨457, true, (85197/500000)⟩⟩, ⟨.polynomial 57, [83, 68, 46, 69, 22], ⟨59, true, (53099/500000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (53099/500000)⟩, ⟨457, true, (85197/500000)⟩, ⟨379, true, (181143/1000000)⟩, ⟨17, true, (111041/1000000)⟩, ⟨57, true, (35347/250000)⟩, ⟨137, true, (19511/125000)⟩, ⟨14, true, (30869/100000)⟩, ⟨45, true, (254323/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [16, 70, 2, 76, 24], ⟨359, true, (129311/1000000)⟩⟩, ⟨.polynomial 11, [84, 30, 14, 10, 16, 88, 44], ⟨56, true, (88407/500000)⟩⟩, ⟨.polynomial 59, [84, 86, 14, 30, 18, 5, 58], ⟨47, true, (16001/62500)⟩⟩, ⟨.polynomial 60, [15, 91, 48, 89, 19, 22, 46], ⟨89, true, (27141/62500)⟩⟩, ⟨.polynomial 61, [14, 92, 82, 23, 49, 89, 63], ⟨136, true, (31387/250000)⟩⟩, ⟨.polynomial 62, [77, 1, 72, 5, 16, 89, 65], ⟨578, true, (97833/500000)⟩⟩, ⟨.polynomial 63, [13, 52, 83, 50, 92, 21, 49], ⟨58, true, (363847/1000000)⟩⟩, ⟨.polynomial 64, [24, 78, 9, 20, 23, 79, 65], ⟨479, true, (141421/1000000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (141421/1000000)⟩, ⟨58, true, (363847/1000000)⟩, ⟨578, true, (97833/500000)⟩, ⟨136, true, (31387/250000)⟩, ⟨89, true, (27141/62500)⟩, ⟨47, true, (16001/62500)⟩, ⟨56, true, (88407/500000)⟩, ⟨359, true, (129311/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [98, 80, 91, 11, 97, 83, 45], ⟨45, true, (67431/250000)⟩⟩, ⟨.polynomial 66, [86, 12, 2, 84, 95, 81, 73], ⟨178, true, (10161/100000)⟩⟩, ⟨.polynomial 20, [93, 78, 23, 89, 25, 84, 53], ⟨568, true, (68127/500000)⟩⟩, ⟨.polynomial 67, [23, 90, 56, 85, 27, 79, 54], ⟨689, true, (35481/250000)⟩⟩, ⟨.polynomial 21, [101, 22, 32, 90, 56, 42, 70], ⟨69, true, (123087/500000)⟩⟩, ⟨.polynomial 22, [102, 79, 28, 97, 57, 83, 76], ⟨379, true, (19143/100000)⟩⟩, ⟨.polynomial 68, [25, 98, 33, 84, 7, 80, 77], ⟨789, true, (33939/200000)⟩⟩, ⟨.polynomial 69, [24, 102, 96], ⟨34, true, (145901/500000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (145901/500000)⟩, ⟨789, true, (33939/200000)⟩, ⟨379, true, (19143/100000)⟩, ⟨69, true, (123087/500000)⟩, ⟨689, true, (35481/250000)⟩, ⟨568, true, (68127/500000)⟩, ⟨178, true, (10161/100000)⟩, ⟨45, true, (67431/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨34, true, (145901/500000)⟩, ⟨789, true, (33939/200000)⟩, ⟨379, true, (19143/100000)⟩, ⟨69, true, (123087/500000)⟩, ⟨689, true, (35481/250000)⟩, ⟨568, true, (68127/500000)⟩, ⟨178, true, (10161/100000)⟩, ⟨45, true, (67431/250000)⟩, ⟨479, true, (141421/1000000)⟩, ⟨578, true, (97833/500000)⟩, ⟨136, true, (31387/250000)⟩, ⟨47, true, (16001/62500)⟩, ⟨56, true, (88407/500000)⟩, ⟨359, true, (129311/1000000)⟩, ⟨59, true, (53099/500000)⟩, ⟨457, true, (85197/500000)⟩, ⟨17, true, (111041/1000000)⟩, ⟨57, true, (35347/250000)⟩, ⟨137, true, (19511/125000)⟩, ⟨14, true, (30869/100000)⟩, ⟨148, true, (87983/500000)⟩, ⟨36, true, (52901/500000)⟩, ⟨378, true, (141537/500000)⟩, ⟨349, true, (33167/100000)⟩, ⟨18, true, (234509/500000)⟩, ⟨579, false, (41649/200000)⟩, ⟨789, false, (17441/40000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨37, true, (162903/500000)⟩, ⟨16, true, (141509/500000)⟩, ⟨478, true, (35723/250000)⟩, ⟨357, true, (287783/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 30, 32, 35, 38, 39, 40, 42, 43, 44, 45, 50, 54, 55, 56, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [17, 16, 58], ⟨15, true, (345429/1000000)⟩⟩, ⟨.polynomial 25, [13, 72, 6], ⟨58, true, (101517/250000)⟩⟩, ⟨.polynomial 70, [18, 72, 55], ⟨19, true, (297041/1000000)⟩⟩, ⟨.polynomial 27, [74, 6, 7], ⟨89, true, (240549/500000)⟩⟩, ⟨.polynomial 71, [37, 22, 62], ⟨135, true, (536871/1000000)⟩⟩, ⟨.polynomial 29, [15, 70, 59], ⟨138, true, (77887/250000)⟩⟩, ⟨.polynomial 30, [24, 8, 59], ⟨139, true, (220259/500000)⟩⟩, ⟨.polynomial 31, [22, 68, 65], ⟨145, true, (178197/500000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (178197/500000)⟩, ⟨139, true, (220259/500000)⟩, ⟨138, true, (77887/250000)⟩, ⟨135, true, (536871/1000000)⟩, ⟨89, true, (240549/500000)⟩, ⟨19, true, (297041/1000000)⟩, ⟨58, true, (101517/250000)⟩, ⟨15, true, (345429/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [69, 16, 61], ⟨149, true, (327421/1000000)⟩⟩, ⟨.polynomial 34, [67, 18, 15], ⟨158, true, (97569/250000)⟩⟩, ⟨.polynomial 72, [16, 63, 11], ⟨189, true, (72861/200000)⟩⟩, ⟨.polynomial 73, [33, 45], ⟨38, true, (19983/200000)⟩⟩, ⟨.polynomial 74, [43, 49], ⟨67, true, (214571/1000000)⟩⟩, ⟨.polynomial 36, [12], ⟨13, true, (345429/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨134, false, (321803/500000)⟩⟩, ⟨.polynomial 75, [10], ⟨345, false, (463129/1000000)⟩⟩]
def state14 : List Endpoint := [⟨345, false, (463129/1000000)⟩, ⟨134, false, (321803/500000)⟩, ⟨13, true, (345429/1000000)⟩, ⟨67, true, (214571/1000000)⟩, ⟨38, true, (19983/200000)⟩, ⟨189, true, (72861/200000)⟩, ⟨158, true, (97569/250000)⟩, ⟨149, true, (327421/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 83, 89, 37, 15, 11, 8], ⟨156, true, (184189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [69, 84, 90, 38, 31, 30, 79], ⟨569, true, (24643/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 85, 91, 39, 34, 36, 79], ⟨167, true, (10213/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [71, 86, 92, 40, 16, 12, 10], ⟨169, true, (158539/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 74, 91, 51, 27, 12, 83], ⟨456, true, (73679/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [69, 75, 92, 52, 32, 82, 53], ⟨467, true, (65943/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [69, 75, 92, 38, 22, 90, 45], ⟨347, true, (165467/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [70, 76, 93, 39, 97, 18, 36], ⟨357, true, (302673/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (302673/1000000)⟩, ⟨347, true, (165467/500000)⟩, ⟨467, true, (65943/500000)⟩, ⟨456, true, (73679/500000)⟩, ⟨169, true, (158539/500000)⟩, ⟨167, true, (10213/100000)⟩, ⟨569, true, (24643/250000)⟩, ⟨156, true, (184189/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [71, 77, 94, 40, 10, 67], ⟨137, false, (319759/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [72, 78, 95, 41, 46, 35, 89], ⟨367, true, (102731/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [73, 79, 96, 42, 33, 18, 88], ⟨457, true, (2343/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [74, 80, 97, 43, 99, 47, 86], ⟨478, true, (75357/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [75, 81, 98, 44, 40, 11, 10], ⟨567, true, (34651/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [76, 82, 99, 45, 27, 19, 84], ⟨578, true, (223967/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [77, 83, 100, 46, 54, 68], ⟨178, false, (7331/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [78, 84, 101, 47, 27, 20], ⟨789, true, (36281/200000)⟩⟩]
def state16 : List Endpoint := [⟨789, true, (36281/200000)⟩, ⟨178, false, (7331/25000)⟩, ⟨578, true, (223967/1000000)⟩, ⟨567, true, (34651/200000)⟩, ⟨478, true, (75357/500000)⟩, ⟨457, true, (2343/12500)⟩, ⟨367, true, (102731/1000000)⟩, ⟨137, false, (319759/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [61, 10, 6, 99, 32, 62], ⟨36, true, (4449/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 11, 7, 100, 18, 94], ⟨146, false, (79039/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [78, 88, 99, 44, 11, 95, 6], ⟨467, true, (13557/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [79, 89, 100, 45, 58, 26, 94], ⟨469, true, (39191/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [79, 89, 38, 54, 22, 33], ⟨17, true, (14219/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [79, 41, 101, 102, 23, 61, 34], ⟨16, true, (330173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [79, 96, 99, 11, 38, 112, 24], ⟨37, true, (347909/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [80, 97, 100, 12, 23, 24], ⟨347, false, (127489/250000)⟩⟩]
def state17 : List Endpoint := [⟨347, false, (127489/250000)⟩, ⟨37, true, (347909/1000000)⟩, ⟨16, true, (330173/1000000)⟩, ⟨17, true, (14219/125000)⟩, ⟨469, true, (39191/250000)⟩, ⟨467, true, (13557/100000)⟩, ⟨146, false, (79039/200000)⟩, ⟨36, true, (4449/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, false, (127489/250000)⟩, ⟨37, true, (347909/1000000)⟩, ⟨16, true, (330173/1000000)⟩, ⟨17, true, (14219/125000)⟩, ⟨469, true, (39191/250000)⟩, ⟨467, true, (13557/100000)⟩, ⟨146, false, (79039/200000)⟩, ⟨36, true, (4449/40000)⟩, ⟨789, true, (36281/200000)⟩, ⟨178, false, (7331/25000)⟩, ⟨578, true, (223967/1000000)⟩, ⟨567, true, (34651/200000)⟩, ⟨478, true, (75357/500000)⟩, ⟨457, true, (2343/12500)⟩, ⟨367, true, (102731/1000000)⟩, ⟨137, false, (319759/1000000)⟩, ⟨357, true, (302673/1000000)⟩, ⟨456, true, (73679/500000)⟩, ⟨169, true, (158539/500000)⟩, ⟨167, true, (10213/100000)⟩, ⟨134, false, (321803/500000)⟩, ⟨13, true, (345429/1000000)⟩, ⟨67, true, (214571/1000000)⟩, ⟨38, true, (19983/200000)⟩, ⟨149, true, (327421/1000000)⟩, ⟨138, true, (77887/250000)⟩, ⟨135, true, (536871/1000000)⟩, ⟨379, true, (19143/100000)⟩, ⟨689, true, (35481/250000)⟩, ⟨178, true, (10161/100000)⟩, ⟨479, true, (141421/1000000)⟩, ⟨359, true, (129311/1000000)⟩, ⟨57, true, (35347/250000)⟩, ⟨14, true, (30869/100000)⟩, ⟨349, true, (33167/100000)⟩, ⟨579, false, (41649/200000)⟩, ⟨789, false, (17441/40000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 25, 26, 27, 28, 31, 34, 35, 42, 44, 46, 48, 53, 57, 59, 63, 65, 66, 67, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [45, 62, 65, 13, 72, 26], ⟨137, true, (156251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [46, 63, 66, 14, 35, 32, 48], ⟨379, false, (97857/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 59, 32, 67, 66, 60, 30], ⟨678, true, (101007/1000000)⟩⟩, ⟨.polynomial 76, [10, 80, 74], ⟨34, true, (11889/40000)⟩⟩, ⟨.polynomial 41, [36, 7, 66], ⟨15, true, (17407/50000)⟩⟩, ⟨.polynomial 42, [7, 80, 63], ⟨18, true, (516173/1000000)⟩⟩, ⟨.polynomial 0, [9, 80, 63], ⟨19, true, (37469/125000)⟩⟩, ⟨.polynomial 77, [29, 82, 4], ⟨78, true, (204289/500000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (204289/500000)⟩, ⟨19, true, (37469/125000)⟩, ⟨18, true, (516173/1000000)⟩, ⟨15, true, (17407/50000)⟩, ⟨34, true, (11889/40000)⟩, ⟨678, true, (101007/1000000)⟩, ⟨379, false, (97857/250000)⟩, ⟨137, true, (156251/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [79, 22, 13], ⟨347, true, (331301/1000000)⟩⟩, ⟨.polynomial 44, [80, 77, 13], ⟨349, true, (85691/250000)⟩⟩, ⟨.polynomial 45, [26, 9, 72], ⟨135, true, (137981/250000)⟩⟩, ⟨.polynomial 78, [10, 38, 68], ⟨139, true, (440681/1000000)⟩⟩, ⟨.polynomial 46, [26, 81, 9], ⟨378, true, (148369/500000)⟩⟩, ⟨.polynomial 47, [26, 78, 75], ⟨145, true, (1167/3125)⟩⟩, ⟨.polynomial 79, [76, 25, 33], ⟨156, true, (73677/200000)⟩⟩, ⟨.polynomial 49, [77, 25, 44], ⟨158, true, (418577/1000000)⟩⟩]
def state19 : List Endpoint := [⟨158, true, (418577/1000000)⟩, ⟨156, true, (73677/200000)⟩, ⟨145, true, (1167/3125)⟩, ⟨378, true, (148369/500000)⟩, ⟨139, true, (440681/1000000)⟩, ⟨135, true, (137981/250000)⟩, ⟨349, true, (85691/250000)⟩, ⟨347, true, (331301/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 80, [45, 73, 24], ⟨189, true, (75203/200000)⟩⟩, ⟨.polynomial 81, [13, 5, 38, 7, 37], ⟨39, true, (96869/250000)⟩⟩, ⟨.polynomial 51, [14, 32, 19, 89, 18], ⟨36, true, (123323/1000000)⟩⟩, ⟨.polynomial 82, [92, 44, 89, 8, 39], ⟨358, true, (139537/1000000)⟩⟩, ⟨.polynomial 52, [53, 87, 96, 6, 75], ⟨148, true, (38521/200000)⟩⟩, ⟨.polynomial 4, [99, 7, 16, 94, 70], ⟨45, true, (34341/125000)⟩⟩, ⟨.polynomial 83, [11, 89, 2, 8, 65], ⟨345, true, (61777/500000)⟩⟩, ⟨.polynomial 53, [44, 47, 16, 95, 70], ⟨14, true, (43653/125000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (43653/125000)⟩, ⟨345, true, (61777/500000)⟩, ⟨45, true, (34341/125000)⟩, ⟨148, true, (38521/200000)⟩, ⟨358, true, (139537/1000000)⟩, ⟨36, true, (123323/1000000)⟩, ⟨39, true, (96869/250000)⟩, ⟨189, true, (75203/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [96, 86, 13, 89, 69], ⟨137, true, (39673/250000)⟩⟩, ⟨.polynomial 54, [26, 85, 99, 41, 23], ⟨57, true, (38643/250000)⟩⟩, ⟨.polynomial 55, [27, 83, 100, 1, 24], ⟨17, true, (30091/250000)⟩⟩, ⟨.polynomial 84, [19, 84, 101, 56, 68], ⟨789, true, (191779/1000000)⟩⟩, ⟨.polynomial 85, [10, 88, 102, 59, 26], ⟨59, true, (3837/31250)⟩⟩, ⟨.polynomial 58, [19, 89, 56, 95, 66], ⟨359, true, (67351/500000)⟩⟩, ⟨.polynomial 86, [54, 11, 18, 107, 20, 32, 50], ⟨69, true, (60451/200000)⟩⟩, ⟨.polynomial 59, [103, 105, 55, 32, 21, 4, 78], ⟨47, true, (35297/125000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (35297/125000)⟩, ⟨69, true, (60451/200000)⟩, ⟨359, true, (67351/500000)⟩, ⟨59, true, (3837/31250)⟩, ⟨789, true, (191779/1000000)⟩, ⟨17, true, (30091/250000)⟩, ⟨57, true, (38643/250000)⟩, ⟨137, true, (39673/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [56, 55, 20, 108, 22, 26, 52], ⟨89, true, (516759/1000000)⟩⟩, ⟨.polynomial 61, [51, 56, 101, 27, 21, 108, 83], ⟨136, true, (137671/1000000)⟩⟩, ⟨.polynomial 62, [96, 1, 63, 5, 18, 108, 85], ⟨578, true, (229489/1000000)⟩⟩, ⟨.polynomial 87, [13, 1, 52, 56, 112, 24, 55], ⟨56, true, (108803/500000)⟩⟩, ⟨.polynomial 63, [14, 61, 103, 57, 112, 25, 56], ⟨58, true, (105539/250000)⟩⟩, ⟨.polynomial 88, [31, 105, 20, 18, 30, 106, 87], ⟨136, true, (69739/500000)⟩⟩, ⟨.polynomial 64, [29, 99, 65, 24, 28, 100, 87], ⟨479, true, (76541/500000)⟩⟩, ⟨.polynomial 89, [16, 97, 106, 1, 109, 24, 45], ⟨358, true, (148589/1000000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (148589/1000000)⟩, ⟨479, true, (76541/500000)⟩, ⟨136, true, (69739/500000)⟩, ⟨58, true, (105539/250000)⟩, ⟨56, true, (108803/500000)⟩, ⟨578, true, (229489/1000000)⟩, ⟨136, true, (137671/1000000)⟩, ⟨89, true, (516759/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨358, true, (148589/1000000)⟩, ⟨479, true, (76541/500000)⟩, ⟨136, true, (69739/500000)⟩, ⟨58, true, (105539/250000)⟩, ⟨56, true, (108803/500000)⟩, ⟨578, true, (229489/1000000)⟩, ⟨47, true, (35297/125000)⟩, ⟨69, true, (60451/200000)⟩, ⟨359, true, (67351/500000)⟩, ⟨789, true, (191779/1000000)⟩, ⟨17, true, (30091/250000)⟩, ⟨57, true, (38643/250000)⟩, ⟨137, true, (39673/250000)⟩, ⟨14, true, (43653/125000)⟩, ⟨345, true, (61777/500000)⟩, ⟨148, true, (38521/200000)⟩, ⟨36, true, (123323/1000000)⟩, ⟨145, true, (1167/3125)⟩, ⟨378, true, (148369/500000)⟩, ⟨139, true, (440681/1000000)⟩, ⟨135, true, (137981/250000)⟩, ⟨349, true, (85691/250000)⟩, ⟨18, true, (516173/1000000)⟩, ⟨34, true, (11889/40000)⟩, ⟨347, false, (127489/250000)⟩, ⟨37, true, (347909/1000000)⟩, ⟨16, true, (330173/1000000)⟩, ⟨178, false, (7331/25000)⟩, ⟨478, true, (75357/500000)⟩, ⟨137, false, (319759/1000000)⟩, ⟨357, true, (302673/1000000)⟩, ⟨134, false, (321803/500000)⟩, ⟨13, true, (345429/1000000)⟩, ⟨149, true, (327421/1000000)⟩, ⟨579, false, (41649/200000)⟩, ⟨789, false, (17441/40000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 26, 27, 28, 29, 30, 34, 36, 40, 41, 42, 49, 52, 55, 56, 60, 61, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [23, 60, 14, 10, 75, 63, 29], ⟨45, true, (143503/500000)⟩⟩, ⟨.polynomial 66, [66, 11, 4, 64, 74, 61, 54], ⟨178, true, (55363/500000)⟩⟩, ⟨.polynomial 90, [67, 14, 2, 65, 70, 62, 29], ⟨345, true, (126947/1000000)⟩⟩, ⟨.polynomial 20, [0, 59, 20, 70, 23, 65, 34], ⟨568, true, (152057/1000000)⟩⟩, ⟨.polynomial 67, [37, 71, 23, 66, 25, 60, 35], ⟨689, true, (80259/500000)⟩⟩, ⟨.polynomial 22, [80, 60, 25, 76, 37, 63, 57], ⟨379, true, (201083/1000000)⟩⟩, ⟨.polynomial 69, [22, 80, 75], ⟨34, true, (309323/1000000)⟩⟩, ⟨.polynomial 24, [18, 17, 67], ⟨15, true, (5749/15625)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (5749/15625)⟩, ⟨34, true, (309323/1000000)⟩, ⟨379, true, (201083/1000000)⟩, ⟨689, true, (80259/500000)⟩, ⟨568, true, (152057/1000000)⟩, ⟨345, true, (126947/1000000)⟩, ⟨178, true, (55363/500000)⟩, ⟨45, true, (143503/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [12, 80, 4], ⟨58, true, (462663/1000000)⟩⟩, ⟨.polynomial 70, [19, 80, 64], ⟨19, true, (76591/250000)⟩⟩, ⟨.polynomial 27, [82, 17, 5], ⟨89, true, (555773/1000000)⟩⟩, ⟨.polynomial 91, [35, 50, 29], ⟨478, false, (231109/500000)⟩⟩, ⟨.polynomial 71, [42, 24, 72], ⟨135, true, (110873/200000)⟩⟩, ⟨.polynomial 92, [50, 7, 47], ⟨359, false, (144831/250000)⟩⟩, ⟨.polynomial 93, [81, 80, 9], ⟨389, true, (173259/500000)⟩⟩, ⟨.polynomial 32, [78, 16, 70], ⟨149, true, (169541/500000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (169541/500000)⟩, ⟨389, true, (173259/500000)⟩, ⟨359, false, (144831/250000)⟩, ⟨135, true, (110873/200000)⟩, ⟨478, false, (231109/500000)⟩, ⟨89, true, (555773/1000000)⟩, ⟨19, true, (76591/250000)⟩, ⟨58, true, (462663/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [76, 21, 14], ⟨158, true, (86643/200000)⟩⟩, ⟨.polynomial 72, [15, 72, 26], ⟨189, true, (79101/200000)⟩⟩, ⟨.polynomial 74, [44, 58], ⟨67, true, (125161/500000)⟩⟩, ⟨.polynomial 94, [4, 5], ⟨358, true, (30057/200000)⟩⟩, ⟨.polynomial 36, [12], ⟨13, true, (5749/15625)⟩⟩, ⟨.polynomial 37, [38], ⟨134, false, (1958/3125)⟩⟩, ⟨.polynomial 75, [19], ⟨135, false, (873053/1000000)⟩⟩, ⟨.polynomial 75, [10], ⟨345, false, (89127/200000)⟩⟩]
def state25 : List Endpoint := [⟨345, false, (89127/200000)⟩, ⟨135, false, (873053/1000000)⟩, ⟨134, false, (1958/3125)⟩, ⟨13, true, (5749/15625)⟩, ⟨358, true, (30057/200000)⟩, ⟨67, true, (125161/500000)⟩, ⟨189, true, (79101/200000)⟩, ⟨158, true, (86643/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [78, 93, 98, 40, 16, 11, 41], ⟨156, true, (389739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [75, 81, 97, 51, 24, 42, 90], ⟨456, true, (151597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [76, 82, 98, 52, 32, 89, 54], ⟨467, true, (2214/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [76, 82, 98, 37, 102, 14, 35], ⟨357, true, (61901/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [77, 83, 99, 38, 7, 74], ⟨137, false, (31493/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [78, 84, 100, 39, 45, 31, 95], ⟨367, true, (109479/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [79, 85, 101, 40, 29, 47, 94], ⟨457, true, (97403/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [80, 86, 102, 41, 104, 46, 92], ⟨478, true, (38571/250000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (38571/250000)⟩, ⟨457, true, (97403/500000)⟩, ⟨367, true, (109479/1000000)⟩, ⟨137, false, (31493/100000)⟩, ⟨357, true, (61901/200000)⟩, ⟨467, true, (2214/15625)⟩, ⟨456, true, (151597/1000000)⟩, ⟨156, true, (389739/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (38571/250000)⟩, ⟨457, true, (97403/500000)⟩, ⟨367, true, (109479/1000000)⟩, ⟨137, false, (31493/100000)⟩, ⟨357, true, (61901/200000)⟩, ⟨467, true, (2214/15625)⟩, ⟨456, true, (151597/1000000)⟩, ⟨156, true, (389739/1000000)⟩, ⟨345, false, (89127/200000)⟩, ⟨135, false, (873053/1000000)⟩, ⟨134, false, (1958/3125)⟩, ⟨13, true, (5749/15625)⟩, ⟨358, true, (30057/200000)⟩, ⟨67, true, (125161/500000)⟩, ⟨189, true, (79101/200000)⟩, ⟨158, true, (86643/200000)⟩, ⟨149, true, (169541/500000)⟩, ⟨135, true, (110873/200000)⟩, ⟨478, false, (231109/500000)⟩, ⟨89, true, (555773/1000000)⟩, ⟨19, true, (76591/250000)⟩, ⟨58, true, (462663/1000000)⟩, ⟨34, true, (309323/1000000)⟩, ⟨379, true, (201083/1000000)⟩, ⟨689, true, (80259/500000)⟩, ⟨178, true, (55363/500000)⟩, ⟨45, true, (143503/500000)⟩, ⟨479, true, (76541/500000)⟩, ⟨136, true, (69739/500000)⟩, ⟨359, true, (67351/500000)⟩, ⟨17, true, (30091/250000)⟩, ⟨14, true, (43653/125000)⟩, ⟨349, true, (85691/250000)⟩, ⟨18, true, (516173/1000000)⟩, ⟨347, false, (127489/250000)⟩, ⟨37, true, (347909/1000000)⟩, ⟨789, false, (17441/40000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨37, false, (124149/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 33, 34, 40, 42, 45, 53, 54, 56, 57, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [49, 54, 70, 30, 21, 15, 56], ⟨578, true, (9813/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [50, 55, 71, 31, 34, 42], ⟨178, false, (283121/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [51, 56, 72, 32, 21, 16], ⟨789, true, (51031/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [37, 8, 5, 71, 25, 38], ⟨36, true, (64927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [38, 9, 6, 72, 14, 66], ⟨146, false, (360823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [39, 10, 7, 73, 44, 23], ⟨468, false, (303743/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 61, 72, 34, 38, 22, 66], ⟨469, true, (159831/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [52, 31, 72, 73, 18, 40, 27], ⟨16, true, (174483/500000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (174483/500000)⟩, ⟨469, true, (159831/1000000)⟩, ⟨468, false, (303743/1000000)⟩, ⟨146, false, (360823/1000000)⟩, ⟨36, true, (64927/500000)⟩, ⟨789, true, (51031/250000)⟩, ⟨178, false, (283121/1000000)⟩, ⟨578, true, (9813/40000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 67, 70, 9, 30, 82, 19], ⟨37, true, (364971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [53, 68, 71, 10, 17, 19], ⟨347, false, (247801/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [54, 69, 72, 11, 79, 27], ⟨137, true, (9943/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [55, 70, 73, 12, 43, 40, 57], ⟨379, false, (194377/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 66, 39, 74, 73, 67, 36], ⟨678, true, (104051/1000000)⟩⟩, ⟨.polynomial 76, [9, 86, 81], ⟨34, true, (157927/500000)⟩⟩, ⟨.polynomial 42, [6, 85, 69], ⟨18, true, (267483/500000)⟩⟩, ⟨.polynomial 77, [28, 86, 2], ⟨78, true, (447373/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (447373/1000000)⟩, ⟨18, true, (267483/500000)⟩, ⟨34, true, (157927/500000)⟩, ⟨678, true, (104051/1000000)⟩, ⟨379, false, (194377/500000)⟩, ⟨137, true, (9943/62500)⟩, ⟨347, false, (247801/500000)⟩, ⟨37, true, (364971/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [84, 18, 21], ⟨347, true, (13767/40000)⟩⟩, ⟨.polynomial 43, [7, 85, 19], ⟨467, false, (293123/1000000)⟩⟩, ⟨.polynomial 44, [86, 83, 11], ⟨349, true, (345831/1000000)⟩⟩, ⟨.polynomial 45, [23, 8, 78], ⟨135, true, (561593/1000000)⟩⟩, ⟨.polynomial 78, [9, 43, 74], ⟨139, true, (453171/1000000)⟩⟩, ⟨.polynomial 47, [22, 83, 80], ⟨145, true, (190403/500000)⟩⟩, ⟨.polynomial 49, [81, 21, 47], ⟨158, true, (449051/1000000)⟩⟩, ⟨.polynomial 80, [48, 77, 20], ⟨189, true, (8157/20000)⟩⟩]
def state29 : List Endpoint := [⟨189, true, (8157/20000)⟩, ⟨158, true, (449051/1000000)⟩, ⟨145, true, (190403/500000)⟩, ⟨139, true, (453171/1000000)⟩, ⟨135, true, (561593/1000000)⟩, ⟨349, true, (345831/1000000)⟩, ⟨467, false, (293123/1000000)⟩, ⟨347, true, (13767/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [10, 26, 15, 92, 14], ⟨36, true, (138259/1000000)⟩⟩, ⟨.polynomial 52, [56, 89, 97, 3, 78], ⟨148, true, (201047/1000000)⟩⟩, ⟨.polynomial 83, [6, 90, 38, 4, 68], ⟨345, true, (26149/200000)⟩⟩, ⟨.polynomial 7, [96, 86, 7, 89, 71], ⟨137, true, (160261/1000000)⟩⟩, ⟨.polynomial 95, [101, 35, 20, 34, 23], ⟨56, true, (61767/250000)⟩⟩, ⟨.polynomial 54, [20, 86, 99, 33, 17], ⟨57, true, (20169/125000)⟩⟩, ⟨.polynomial 55, [21, 84, 100, 2, 18], ⟨17, true, (125649/1000000)⟩⟩, ⟨.polynomial 84, [15, 85, 101, 56, 71], ⟨789, true, (52447/250000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (52447/250000)⟩, ⟨17, true, (125649/1000000)⟩, ⟨57, true, (20169/125000)⟩, ⟨56, true, (61767/250000)⟩, ⟨137, true, (160261/1000000)⟩, ⟨345, true, (26149/200000)⟩, ⟨148, true, (201047/1000000)⟩, ⟨36, true, (138259/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨789, true, (52447/250000)⟩, ⟨17, true, (125649/1000000)⟩, ⟨57, true, (20169/125000)⟩, ⟨56, true, (61767/250000)⟩, ⟨137, true, (160261/1000000)⟩, ⟨345, true, (26149/200000)⟩, ⟨148, true, (201047/1000000)⟩, ⟨36, true, (138259/1000000)⟩, ⟨189, true, (8157/20000)⟩, ⟨158, true, (449051/1000000)⟩, ⟨145, true, (190403/500000)⟩, ⟨139, true, (453171/1000000)⟩, ⟨135, true, (561593/1000000)⟩, ⟨349, true, (345831/1000000)⟩, ⟨467, false, (293123/1000000)⟩, ⟨347, true, (13767/40000)⟩, ⟨18, true, (267483/500000)⟩, ⟨34, true, (157927/500000)⟩, ⟨347, false, (247801/500000)⟩, ⟨37, true, (364971/1000000)⟩, ⟨16, true, (174483/500000)⟩, ⟨468, false, (303743/1000000)⟩, ⟨146, false, (360823/1000000)⟩, ⟨178, false, (283121/1000000)⟩, ⟨478, true, (38571/250000)⟩, ⟨137, false, (31493/100000)⟩, ⟨357, true, (61901/200000)⟩, ⟨156, true, (389739/1000000)⟩, ⟨135, false, (873053/1000000)⟩, ⟨134, false, (1958/3125)⟩, ⟨13, true, (5749/15625)⟩, ⟨149, true, (169541/500000)⟩, ⟨89, true, (555773/1000000)⟩, ⟨19, true, (76591/250000)⟩, ⟨379, true, (201083/1000000)⟩, ⟨178, true, (55363/500000)⟩, ⟨45, true, (143503/500000)⟩, ⟨789, false, (17441/40000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨37, false, (124149/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 23, 24, 26, 27, 30, 32, 35, 36, 39, 41, 42, 43, 48, 51, 52, 55, 57, 58, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [69, 55, 32, 56, 37], ⟨59, true, (138377/1000000)⟩⟩, ⟨.polynomial 58, [14, 57, 35, 63, 39], ⟨359, true, (13791/100000)⟩⟩, ⟨.polynomial 86, [33, 9, 13, 74, 15, 22, 31], ⟨69, true, (334699/1000000)⟩⟩, ⟨.polynomial 59, [71, 72, 34, 22, 16, 4, 49], ⟨47, true, (18739/62500)⟩⟩, ⟨.polynomial 62, [62, 36, 39, 3, 13, 73, 52], ⟨578, true, (125483/500000)⟩⟩, ⟨.polynomial 88, [21, 69, 13, 12, 38, 70, 52], ⟨136, true, (153603/1000000)⟩⟩, ⟨.polynomial 64, [21, 63, 40, 16, 19, 64, 34], ⟨479, true, (161209/1000000)⟩⟩, ⟨.polynomial 96, [43, 61, 70, 27, 78, 34, 29], ⟨58, true, (116319/250000)⟩⟩]
def state31 : List Endpoint := [⟨58, true, (116319/250000)⟩, ⟨479, true, (161209/1000000)⟩, ⟨136, true, (153603/1000000)⟩, ⟨578, true, (125483/500000)⟩, ⟨47, true, (18739/62500)⟩, ⟨69, true, (334699/1000000)⟩, ⟨359, true, (13791/100000)⟩, ⟨59, true, (138377/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 96, [44, 62, 71, 28, 79, 35, 58], ⟨146, true, (95769/500000)⟩⟩, ⟨.polynomial 89, [14, 63, 72, 3, 75, 36, 31], ⟨358, true, (173741/1000000)⟩⟩, ⟨.polynomial 65, [27, 68, 15, 11, 83, 71, 35], ⟨45, true, (6037/20000)⟩⟩, ⟨.polynomial 66, [74, 12, 3, 72, 82, 69, 63], ⟨178, true, (469/4000)⟩⟩, ⟨.polynomial 90, [75, 16, 2, 73, 78, 70, 35], ⟨345, true, (70131/500000)⟩⟩, ⟨.polynomial 20, [0, 67, 23, 78, 25, 73, 42], ⟨568, true, (80349/500000)⟩⟩, ⟨.polynomial 67, [45, 79, 25, 74, 27, 68, 43], ⟨689, true, (6757/40000)⟩⟩, ⟨.polynomial 22, [88, 68, 27, 84, 45, 71, 66], ⟨379, true, (205617/1000000)⟩⟩]
def state32 : List Endpoint := [⟨379, true, (205617/1000000)⟩, ⟨689, true, (6757/40000)⟩, ⟨568, true, (80349/500000)⟩, ⟨345, true, (70131/500000)⟩, ⟨178, true, (469/4000)⟩, ⟨45, true, (6037/20000)⟩, ⟨358, true, (173741/1000000)⟩, ⟨146, true, (95769/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [23, 88, 83], ⟨34, true, (324259/1000000)⟩⟩, ⟨.polynomial 97, [56, 13, 35], ⟨34, false, (816523/1000000)⟩⟩, ⟨.polynomial 24, [20, 19, 76], ⟨15, true, (380001/1000000)⟩⟩, ⟨.polynomial 25, [22, 89, 5], ⟨58, true, (250383/500000)⟩⟩, ⟨.polynomial 70, [21, 89, 73], ⟨19, true, (311649/1000000)⟩⟩, ⟨.polynomial 27, [91, 18, 6], ⟨89, true, (37289/62500)⟩⟩, ⟨.polynomial 98, [89, 16, 13], ⟨134, true, (438141/1000000)⟩⟩, ⟨.polynomial 99, [52, 63, 29], ⟨138, false, (674513/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, false, (674513/1000000)⟩, ⟨134, true, (438141/1000000)⟩, ⟨89, true, (37289/62500)⟩, ⟨19, true, (311649/1000000)⟩, ⟨58, true, (250383/500000)⟩, ⟨15, true, (380001/1000000)⟩, ⟨34, false, (816523/1000000)⟩, ⟨34, true, (324259/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [50, 28, 82], ⟨135, true, (281383/500000)⟩⟩, ⟨.polynomial 32, [86, 18, 78], ⟨149, true, (347209/1000000)⟩⟩, ⟨.polynomial 34, [84, 21, 14], ⟨158, true, (14413/31250)⟩⟩, ⟨.polynomial 72, [15, 80, 27], ⟨189, true, (210019/500000)⟩⟩, ⟨.polynomial 100, [42, 49], ⟨478, false, (41691/100000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (380001/1000000)⟩⟩, ⟨.polynomial 37, [40], ⟨134, false, (309597/500000)⟩⟩, ⟨.polynomial 37, [8], ⟨145, false, (561859/1000000)⟩⟩]
def state34 : List Endpoint := [⟨145, false, (561859/1000000)⟩, ⟨134, false, (309597/500000)⟩, ⟨13, true, (380001/1000000)⟩, ⟨478, false, (41691/100000)⟩, ⟨189, true, (210019/500000)⟩, ⟨158, true, (14413/31250)⟩, ⟨149, true, (347209/1000000)⟩, ⟨135, true, (281383/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨145, false, (561859/1000000)⟩, ⟨134, false, (309597/500000)⟩, ⟨13, true, (380001/1000000)⟩, ⟨478, false, (41691/100000)⟩, ⟨189, true, (210019/500000)⟩, ⟨158, true, (14413/31250)⟩, ⟨149, true, (347209/1000000)⟩, ⟨135, true, (281383/500000)⟩, ⟨138, false, (674513/1000000)⟩, ⟨134, true, (438141/1000000)⟩, ⟨89, true, (37289/62500)⟩, ⟨19, true, (311649/1000000)⟩, ⟨58, true, (250383/500000)⟩, ⟨15, true, (380001/1000000)⟩, ⟨34, false, (816523/1000000)⟩, ⟨34, true, (324259/1000000)⟩, ⟨379, true, (205617/1000000)⟩, ⟨689, true, (6757/40000)⟩, ⟨345, true, (70131/500000)⟩, ⟨178, true, (469/4000)⟩, ⟨45, true, (6037/20000)⟩, ⟨358, true, (173741/1000000)⟩, ⟨136, true, (153603/1000000)⟩, ⟨47, true, (18739/62500)⟩, ⟨359, true, (13791/100000)⟩, ⟨17, true, (125649/1000000)⟩, ⟨148, true, (201047/1000000)⟩, ⟨36, true, (138259/1000000)⟩, ⟨145, true, (190403/500000)⟩, ⟨349, true, (345831/1000000)⟩, ⟨18, true, (267483/500000)⟩, ⟨347, false, (247801/500000)⟩, ⟨37, true, (364971/1000000)⟩, ⟨16, true, (174483/500000)⟩, ⟨478, true, (38571/250000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 26, 28, 30, 33, 38, 39, 42, 45, 48, 50, 51, 52, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [18], ⟨135, false, (429869/500000)⟩⟩, ⟨.polynomial 75, [8], ⟨345, false, (218617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [16, 64, 68, 29, 15, 9, 30], ⟨156, true, (400953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [47, 52, 67, 36, 23, 31, 61], ⟨456, true, (7717/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [48, 53, 68, 37, 27, 60, 38], ⟨467, true, (29389/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [48, 53, 68, 30, 72, 12, 29], ⟨357, true, (313139/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [49, 54, 69, 31, 8, 47], ⟨137, false, (312341/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [50, 55, 70, 32, 34, 29, 66], ⟨367, true, (23143/200000)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (23143/200000)⟩, ⟨137, false, (312341/1000000)⟩, ⟨357, true, (313139/1000000)⟩, ⟨467, true, (29389/200000)⟩, ⟨456, true, (7717/50000)⟩, ⟨156, true, (400953/1000000)⟩, ⟨345, false, (218617/500000)⟩, ⟨135, false, (429869/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [51, 56, 71, 33, 28, 36, 65], ⟨457, true, (49893/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [52, 57, 72, 34, 74, 35, 63], ⟨478, true, (2439/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [53, 58, 73, 35, 22, 15, 60], ⟨578, true, (259509/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [54, 59, 74, 36, 41, 48], ⟨178, false, (17443/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [55, 60, 75, 37, 22, 16], ⟨789, true, (109077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [44, 8, 5, 75, 28, 45], ⟨36, true, (36049/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [45, 9, 6, 76, 15, 70], ⟨146, false, (340979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [46, 10, 7, 77, 50, 18], ⟨468, false, (33723/125000)⟩⟩]
def state36 : List Endpoint := [⟨468, false, (33723/125000)⟩, ⟨146, false, (340979/1000000)⟩, ⟨36, true, (36049/250000)⟩, ⟨789, true, (109077/500000)⟩, ⟨178, false, (17443/62500)⟩, ⟨578, true, (259509/1000000)⟩, ⟨478, true, (2439/15625)⟩, ⟨457, true, (49893/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [24, 65, 76, 38, 45, 22, 70], ⟨469, true, (162909/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [57, 34, 76, 77, 19, 47, 28], ⟨16, true, (179241/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 71, 74, 9, 33, 85, 20], ⟨37, true, (189029/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 72, 75, 10, 17, 20], ⟨347, false, (243293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [20, 73, 76, 11, 29, 27], ⟨137, true, (20709/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [21, 74, 77, 12, 50, 45, 62], ⟨379, false, (38151/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [22, 75, 78, 13, 79, 61], ⟨479, false, (182353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [23, 76, 79, 14, 77, 73, 60], ⟨789, false, (430793/1000000)⟩⟩]
def state37 : List Endpoint := [⟨789, false, (430793/1000000)⟩, ⟨479, false, (182353/500000)⟩, ⟨379, false, (38151/100000)⟩, ⟨137, true, (20709/125000)⟩, ⟨347, false, (243293/500000)⟩, ⟨37, true, (189029/500000)⟩, ⟨16, true, (179241/500000)⟩, ⟨469, true, (162909/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [10, 90, 86], ⟨34, true, (82549/250000)⟩⟩, ⟨.polynomial 42, [7, 89, 74], ⟨18, true, (272241/500000)⟩⟩, ⟨.polynomial 43, [88, 18, 21], ⟨347, true, (17783/50000)⟩⟩, ⟨.polynomial 43, [7, 89, 19], ⟨467, false, (277871/1000000)⟩⟩, ⟨.polynomial 44, [90, 87, 11], ⟨349, true, (348909/1000000)⟩⟩, ⟨.polynomial 45, [23, 8, 82], ⟨135, true, (571811/1000000)⟩⟩, ⟨.polynomial 78, [9, 46, 78], ⟨139, true, (464289/1000000)⟩⟩, ⟨.polynomial 47, [22, 87, 84], ⟨145, true, (96393/250000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (96393/250000)⟩, ⟨139, true, (464289/1000000)⟩, ⟨135, true, (571811/1000000)⟩, ⟨349, true, (348909/1000000)⟩, ⟨467, false, (277871/1000000)⟩, ⟨347, true, (17783/50000)⟩, ⟨18, true, (272241/500000)⟩, ⟨34, true, (82549/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [85, 21, 51], ⟨158, true, (469759/1000000)⟩⟩, ⟨.polynomial 80, [52, 81, 20], ⟨189, true, (107101/250000)⟩⟩, ⟨.polynomial 51, [9, 26, 15, 96, 14], ⟨36, true, (150781/1000000)⟩⟩, ⟨.polynomial 101, [96, 92, 6, 93, 33], ⟨489, true, (46997/500000)⟩⟩, ⟨.polynomial 83, [6, 94, 57, 4, 74], ⟨345, true, (143539/1000000)⟩⟩, ⟨.polynomial 102, [95, 89, 94, 4, 37], ⟨589, true, (23287/250000)⟩⟩, ⟨.polynomial 53, [40, 44, 49, 47, 79], ⟨14, true, (38911/100000)⟩⟩, ⟨.polynomial 7, [48, 92, 9, 95, 39], ⟨137, true, (167169/1000000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (167169/1000000)⟩, ⟨14, true, (38911/100000)⟩, ⟨589, true, (23287/250000)⟩, ⟨345, true, (143539/1000000)⟩, ⟨489, true, (46997/500000)⟩, ⟨36, true, (150781/1000000)⟩, ⟨189, true, (107101/250000)⟩, ⟨158, true, (469759/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨137, true, (167169/1000000)⟩, ⟨14, true, (38911/100000)⟩, ⟨589, true, (23287/250000)⟩, ⟨345, true, (143539/1000000)⟩, ⟨489, true, (46997/500000)⟩, ⟨36, true, (150781/1000000)⟩, ⟨189, true, (107101/250000)⟩, ⟨158, true, (469759/1000000)⟩, ⟨145, true, (96393/250000)⟩, ⟨139, true, (464289/1000000)⟩, ⟨135, true, (571811/1000000)⟩, ⟨349, true, (348909/1000000)⟩, ⟨467, false, (277871/1000000)⟩, ⟨347, true, (17783/50000)⟩, ⟨18, true, (272241/500000)⟩, ⟨34, true, (82549/250000)⟩, ⟨789, false, (430793/1000000)⟩, ⟨479, false, (182353/500000)⟩, ⟨379, false, (38151/100000)⟩, ⟨347, false, (243293/500000)⟩, ⟨37, true, (189029/500000)⟩, ⟨16, true, (179241/500000)⟩, ⟨468, false, (33723/125000)⟩, ⟨146, false, (340979/1000000)⟩, ⟨178, false, (17443/62500)⟩, ⟨478, true, (2439/15625)⟩, ⟨137, false, (312341/1000000)⟩, ⟨357, true, (313139/1000000)⟩, ⟨456, true, (7717/50000)⟩, ⟨156, true, (400953/1000000)⟩, ⟨135, false, (429869/500000)⟩, ⟨134, false, (309597/500000)⟩, ⟨13, true, (380001/1000000)⟩, ⟨149, true, (347209/1000000)⟩, ⟨134, true, (438141/1000000)⟩, ⟨89, true, (37289/62500)⟩, ⟨19, true, (311649/1000000)⟩, ⟨379, true, (205617/1000000)⟩, ⟨178, true, (469/4000)⟩, ⟨45, true, (6037/20000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 28, 30, 33, 34, 36, 37, 39, 41, 42, 46, 49, 50, 51, 56, 59, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 95, [69, 29, 21, 28, 23], ⟨56, true, (13581/50000)⟩⟩, ⟨.polynomial 54, [21, 56, 67, 28, 19], ⟨57, true, (168491/1000000)⟩⟩, ⟨.polynomial 55, [22, 55, 68, 2, 20], ⟨17, true, (33227/250000)⟩⟩, ⟨.polynomial 103, [71, 10, 17, 64, 53], ⟨148, true, (103651/500000)⟩⟩, ⟨.polynomial 57, [70, 6, 39, 59, 20], ⟨59, true, (37227/250000)⟩⟩, ⟨.polynomial 104, [71, 11, 40, 58, 53], ⟨789, true, (219949/1000000)⟩⟩, ⟨.polynomial 58, [17, 61, 43, 66, 23], ⟨359, true, (35351/250000)⟩⟩, ⟨.polynomial 86, [40, 12, 16, 76, 18, 28, 38], ⟨69, true, (89071/250000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (89071/250000)⟩, ⟨359, true, (35351/250000)⟩, ⟨789, true, (219949/1000000)⟩, ⟨59, true, (37227/250000)⟩, ⟨148, true, (103651/500000)⟩, ⟨17, true, (33227/250000)⟩, ⟨57, true, (168491/1000000)⟩, ⟨56, true, (13581/50000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [42, 74, 41, 28, 19, 5, 54], ⟨47, true, (633/2000)⟩⟩, ⟨.polynomial 62, [66, 44, 47, 4, 16, 75, 57], ⟨578, true, (269107/1000000)⟩⟩, ⟨.polynomial 105, [57, 41, 24, 21, 46, 74, 16], ⟨34, false, (37787/50000)⟩⟩, ⟨.polynomial 88, [25, 73, 17, 16, 47, 74, 58], ⟨136, true, (20567/125000)⟩⟩, ⟨.polynomial 64, [25, 68, 49, 20, 23, 69, 42], ⟨479, true, (168429/1000000)⟩⟩, ⟨.polynomial 96, [52, 67, 74, 34, 81, 42, 36], ⟨58, true, (254087/500000)⟩⟩, ⟨.polynomial 96, [53, 68, 75, 35, 82, 43, 64], ⟨146, true, (197693/1000000)⟩⟩, ⟨.polynomial 89, [18, 69, 76, 3, 79, 44, 38], ⟨358, true, (193383/1000000)⟩⟩]
def state41 : List Endpoint := [⟨358, true, (193383/1000000)⟩, ⟨146, true, (197693/1000000)⟩, ⟨58, true, (254087/500000)⟩, ⟨479, true, (168429/1000000)⟩, ⟨136, true, (20567/125000)⟩, ⟨34, false, (37787/50000)⟩, ⟨578, true, (269107/1000000)⟩, ⟨47, true, (633/2000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 65, [31, 73, 19, 13, 86, 75, 42], ⟨45, true, (63421/200000)⟩⟩, ⟨.polynomial 66, [78, 14, 3, 76, 85, 74, 69], ⟨178, true, (124011/1000000)⟩⟩, ⟨.polynomial 90, [79, 18, 2, 77, 82, 75, 42], ⟨345, true, (4723/31250)⟩⟩, ⟨.polynomial 20, [0, 73, 27, 82, 29, 77, 50], ⟨568, true, (83247/500000)⟩⟩, ⟨.polynomial 67, [53, 83, 29, 78, 31, 74, 51], ⟨689, true, (174287/1000000)⟩⟩, ⟨.polynomial 22, [91, 74, 31, 87, 53, 76, 72], ⟨379, true, (208757/1000000)⟩⟩, ⟨.polynomial 69, [27, 91, 87], ⟨34, true, (336781/1000000)⟩⟩, ⟨.polynomial 24, [21, 20, 80], ⟨15, true, (394399/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (394399/1000000)⟩, ⟨34, true, (336781/1000000)⟩, ⟨379, true, (208757/1000000)⟩, ⟨689, true, (174287/1000000)⟩, ⟨568, true, (83247/500000)⟩, ⟨345, true, (4723/31250)⟩, ⟨178, true, (124011/1000000)⟩, ⟨45, true, (63421/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [23, 91, 4], ⟨58, true, (265557/500000)⟩⟩, ⟨.polynomial 70, [22, 91, 78], ⟨19, true, (79727/250000)⟩⟩, ⟨.polynomial 27, [93, 18, 5], ⟨89, true, (623571/1000000)⟩⟩, ⟨.polynomial 98, [92, 15, 12], ⟨134, true, (455229/1000000)⟩⟩, ⟨.polynomial 99, [59, 68, 24], ⟨138, false, (165223/250000)⟩⟩, ⟨.polynomial 71, [56, 29, 86], ⟨135, true, (143327/250000)⟩⟩, ⟨.polynomial 32, [89, 17, 83], ⟨149, true, (354429/1000000)⟩⟩, ⟨.polynomial 34, [88, 21, 13], ⟨158, true, (243059/500000)⟩⟩]
def state43 : List Endpoint := [⟨158, true, (243059/500000)⟩, ⟨149, true, (354429/1000000)⟩, ⟨135, true, (143327/250000)⟩, ⟨138, false, (165223/250000)⟩, ⟨134, true, (455229/1000000)⟩, ⟨89, true, (623571/1000000)⟩, ⟨19, true, (79727/250000)⟩, ⟨58, true, (265557/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨158, true, (243059/500000)⟩, ⟨149, true, (354429/1000000)⟩, ⟨135, true, (143327/250000)⟩, ⟨138, false, (165223/250000)⟩, ⟨134, true, (455229/1000000)⟩, ⟨89, true, (623571/1000000)⟩, ⟨19, true, (79727/250000)⟩, ⟨58, true, (265557/500000)⟩, ⟨15, true, (394399/1000000)⟩, ⟨34, true, (336781/1000000)⟩, ⟨379, true, (208757/1000000)⟩, ⟨689, true, (174287/1000000)⟩, ⟨345, true, (4723/31250)⟩, ⟨178, true, (124011/1000000)⟩, ⟨45, true, (63421/200000)⟩, ⟨358, true, (193383/1000000)⟩, ⟨146, true, (197693/1000000)⟩, ⟨136, true, (20567/125000)⟩, ⟨34, false, (37787/50000)⟩, ⟨47, true, (633/2000)⟩, ⟨359, true, (35351/250000)⟩, ⟨789, true, (219949/1000000)⟩, ⟨148, true, (103651/500000)⟩, ⟨17, true, (33227/250000)⟩, ⟨14, true, (38911/100000)⟩, ⟨589, true, (23287/250000)⟩, ⟨489, true, (46997/500000)⟩, ⟨36, true, (150781/1000000)⟩, ⟨145, true, (96393/250000)⟩, ⟨349, true, (348909/1000000)⟩, ⟨467, false, (277871/1000000)⟩, ⟨18, true, (272241/500000)⟩, ⟨347, false, (243293/500000)⟩, ⟨37, true, (189029/500000)⟩, ⟨16, true, (179241/500000)⟩, ⟨468, false, (33723/125000)⟩, ⟨478, true, (2439/15625)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 23, 25, 26, 28, 29, 33, 34, 36, 37, 40, 43, 44, 46, 51, 52, 53, 54, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [13, 49, 21], ⟨189, true, (2731/6250)⟩⟩, ⟨.polynomial 100, [31, 36], ⟨478, false, (188699/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (394399/1000000)⟩⟩, ⟨.polynomial 37, [31], ⟨134, false, (153607/250000)⟩⟩, ⟨.polynomial 37, [8], ⟨145, false, (544771/1000000)⟩⟩, ⟨.polynomial 75, [17], ⟨135, false, (26527/31250)⟩⟩, ⟨.polynomial 75, [8], ⟨345, false, (106673/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [25, 68, 72, 34, 15, 9, 35], ⟨156, true, (2561/6250)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (2561/6250)⟩, ⟨345, false, (106673/250000)⟩, ⟨135, false, (26527/31250)⟩, ⟨145, false, (544771/1000000)⟩, ⟨134, false, (153607/250000)⟩, ⟨13, true, (394399/1000000)⟩, ⟨478, false, (188699/500000)⟩, ⟨189, true, (2731/6250)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [54, 58, 71, 42, 27, 63, 44], ⟨467, true, (75321/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [54, 58, 71, 32, 18, 13, 38], ⟨347, true, (91479/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [55, 59, 72, 33, 76, 12, 30], ⟨357, true, (63479/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [56, 60, 73, 34, 8, 54], ⟨137, false, (309251/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [57, 61, 74, 35, 39, 29, 70], ⟨367, true, (30187/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [58, 62, 75, 36, 27, 41, 69], ⟨457, true, (50967/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [59, 63, 76, 37, 78, 36, 40], ⟨478, true, (79003/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [60, 64, 77, 38, 22, 15, 40], ⟨578, true, (271449/1000000)⟩⟩]
def state45 : List Endpoint := [⟨578, true, (271449/1000000)⟩, ⟨478, true, (79003/500000)⟩, ⟨457, true, (50967/250000)⟩, ⟨367, true, (30187/250000)⟩, ⟨137, false, (309251/1000000)⟩, ⟨357, true, (63479/200000)⟩, ⟨347, true, (91479/250000)⟩, ⟨467, true, (75321/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [61, 65, 78, 39, 47, 55], ⟨178, false, (277047/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [62, 66, 79, 40, 22, 16], ⟨789, true, (227567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [50, 9, 5, 79, 27, 51], ⟨36, true, (15583/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [51, 10, 6, 80, 15, 74], ⟨146, false, (326747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [52, 11, 7, 81, 57, 18], ⟨468, false, (48799/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [24, 71, 80, 38, 50, 22, 47], ⟨469, true, (166513/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [64, 33, 80, 81, 19, 53, 28], ⟨16, true, (368379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 76, 78, 9, 32, 89, 20], ⟨37, true, (48909/125000)⟩⟩]
def state46 : List Endpoint := [⟨37, true, (48909/125000)⟩, ⟨16, true, (368379/1000000)⟩, ⟨469, true, (166513/1000000)⟩, ⟨468, false, (48799/200000)⟩, ⟨146, false, (326747/1000000)⟩, ⟨36, true, (15583/100000)⟩, ⟨789, true, (227567/1000000)⟩, ⟨178, false, (277047/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [19, 77, 79, 10, 48, 32], ⟨17, true, (26751/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 78, 80, 11, 18, 21], ⟨347, false, (29843/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [21, 79, 81, 12, 30, 28], ⟨137, true, (35117/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [22, 80, 82, 13, 56, 47, 70], ⟨379, false, (46339/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [23, 81, 83, 14, 84, 69], ⟨479, false, (358323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [24, 82, 84, 15, 55, 54, 68], ⟨789, false, (105617/250000)⟩⟩, ⟨.polynomial 76, [11, 95, 91], ⟨34, true, (34183/100000)⟩⟩, ⟨.polynomial 42, [8, 94, 81], ⟨18, true, (554379/1000000)⟩⟩]
def state47 : List Endpoint := [⟨18, true, (554379/1000000)⟩, ⟨34, true, (34183/100000)⟩, ⟨789, false, (105617/250000)⟩, ⟨479, false, (358323/1000000)⟩, ⟨379, false, (46339/125000)⟩, ⟨137, true, (35117/200000)⟩, ⟨347, false, (29843/62500)⟩, ⟨17, true, (26751/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨18, true, (554379/1000000)⟩, ⟨34, true, (34183/100000)⟩, ⟨789, false, (105617/250000)⟩, ⟨479, false, (358323/1000000)⟩, ⟨379, false, (46339/125000)⟩, ⟨137, true, (35117/200000)⟩, ⟨347, false, (29843/62500)⟩, ⟨17, true, (26751/200000)⟩, ⟨37, true, (48909/125000)⟩, ⟨16, true, (368379/1000000)⟩, ⟨469, true, (166513/1000000)⟩, ⟨468, false, (48799/200000)⟩, ⟨146, false, (326747/1000000)⟩, ⟨789, true, (227567/1000000)⟩, ⟨178, false, (277047/1000000)⟩, ⟨578, true, (271449/1000000)⟩, ⟨478, true, (79003/500000)⟩, ⟨457, true, (50967/250000)⟩, ⟨367, true, (30187/250000)⟩, ⟨137, false, (309251/1000000)⟩, ⟨357, true, (63479/200000)⟩, ⟨347, true, (91479/250000)⟩, ⟨156, true, (2561/6250)⟩, ⟨135, false, (26527/31250)⟩, ⟨145, false, (544771/1000000)⟩, ⟨134, false, (153607/250000)⟩, ⟨13, true, (394399/1000000)⟩, ⟨149, true, (354429/1000000)⟩, ⟨134, true, (455229/1000000)⟩, ⟨89, true, (623571/1000000)⟩, ⟨379, true, (208757/1000000)⟩, ⟨178, true, (124011/1000000)⟩, ⟨45, true, (63421/200000)⟩, ⟨358, true, (193383/1000000)⟩, ⟨146, true, (197693/1000000)⟩, ⟨14, true, (38911/100000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 33, 36, 37, 42, 45, 46, 47, 48, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 0, [7, 60, 47], ⟨19, true, (63951/200000)⟩⟩, ⟨.polynomial 44, [60, 57, 11], ⟨349, true, (352513/1000000)⟩⟩, ⟨.polynomial 45, [22, 7, 53], ⟨135, true, (29299/50000)⟩⟩, ⟨.polynomial 78, [8, 33, 50], ⟨139, true, (238671/500000)⟩⟩, ⟨.polynomial 47, [21, 57, 55], ⟨145, true, (97467/250000)⟩⟩, ⟨.polynomial 49, [56, 20, 36], ⟨158, true, (24423/50000)⟩⟩, ⟨.polynomial 80, [37, 53, 19], ⟨189, true, (222289/500000)⟩⟩, ⟨.polynomial 81, [8, 3, 33, 5, 32], ⟨39, true, (1537/3125)⟩⟩]
def state48 : List Endpoint := [⟨39, true, (1537/3125)⟩, ⟨189, true, (222289/500000)⟩, ⟨158, true, (24423/50000)⟩, ⟨145, true, (97467/250000)⟩, ⟨139, true, (238671/500000)⟩, ⟨135, true, (29299/50000)⟩, ⟨349, true, (352513/1000000)⟩, ⟨19, true, (63951/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [9, 26, 16, 67, 14], ⟨36, true, (3253/20000)⟩⟩, ⟨.polynomial 106, [10, 36, 44, 7, 34], ⟨49, true, (52553/125000)⟩⟩, ⟨.polynomial 107, [69, 37, 8, 44, 35], ⟨469, true, (167067/1000000)⟩⟩, ⟨.polynomial 83, [8, 66, 44, 6, 49], ⟨345, true, (155151/1000000)⟩⟩, ⟨.polynomial 102, [67, 62, 66, 6, 36], ⟨589, true, (99263/1000000)⟩⟩, ⟨.polynomial 53, [39, 40, 12, 41, 54], ⟨14, true, (103387/250000)⟩⟩, ⟨.polynomial 7, [42, 65, 11, 67, 38], ⟨137, true, (44437/250000)⟩⟩, ⟨.polynomial 54, [23, 64, 75, 35, 19], ⟨57, true, (88891/500000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (88891/500000)⟩, ⟨137, true, (44437/250000)⟩, ⟨14, true, (103387/250000)⟩, ⟨589, true, (99263/1000000)⟩, ⟨345, true, (155151/1000000)⟩, ⟨469, true, (167067/1000000)⟩, ⟨49, true, (52553/125000)⟩, ⟨36, true, (3253/20000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 55, [24, 63, 76, 1, 20], ⟨17, true, (142749/1000000)⟩⟩, ⟨.polynomial 55, [25, 64, 77, 2, 53], ⟨379, true, (213893/1000000)⟩⟩, ⟨.polynomial 108, [39, 65, 0, 71, 37], ⟨479, true, (174363/1000000)⟩⟩, ⟨.polynomial 103, [81, 13, 19, 74, 64], ⟨148, true, (42861/200000)⟩⟩, ⟨.polynomial 109, [82, 7, 49, 75, 65], ⟨489, true, (611/6250)⟩⟩, ⟨.polynomial 57, [81, 8, 50, 70, 23], ⟨59, true, (159121/1000000)⟩⟩, ⟨.polynomial 104, [82, 15, 51, 69, 65], ⟨789, true, (114601/500000)⟩⟩, ⟨.polynomial 58, [21, 72, 5, 77, 26], ⟨359, true, (73503/500000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (73503/500000)⟩, ⟨789, true, (114601/500000)⟩, ⟨59, true, (159121/1000000)⟩, ⟨489, true, (611/6250)⟩, ⟨148, true, (42861/200000)⟩, ⟨479, true, (174363/1000000)⟩, ⟨379, true, (213893/1000000)⟩, ⟨17, true, (142749/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 86, [51, 15, 20, 87, 22, 33, 49], ⟨69, true, (188711/500000)⟩⟩, ⟨.polynomial 12, [20, 85, 76, 15, 78, 3, 68], ⟨457, true, (41603/200000)⟩⟩, ⟨.polynomial 105, [68, 51, 26, 24, 25, 84, 19], ⟨34, false, (176223/250000)⟩⟩, ⟨.polynomial 88, [27, 83, 20, 18, 26, 84, 69], ⟨136, true, (175249/1000000)⟩⟩, ⟨.polynomial 110, [54, 9, 27, 49, 20, 81, 69], ⟨47, true, (167763/500000)⟩⟩, ⟨.polynomial 64, [50, 79, 11, 24, 27, 80, 52], ⟨479, true, (88473/500000)⟩⟩, ⟨.polynomial 96, [62, 78, 85, 39, 92, 52, 42], ⟨58, true, (544987/1000000)⟩⟩, ⟨.polynomial 96, [63, 79, 86, 40, 93, 53, 76], ⟨146, true, (40633/200000)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (40633/200000)⟩, ⟨58, true, (544987/1000000)⟩, ⟨479, true, (88473/500000)⟩, ⟨47, true, (167763/500000)⟩, ⟨136, true, (175249/1000000)⟩, ⟨34, false, (176223/250000)⟩, ⟨457, true, (41603/200000)⟩, ⟨69, true, (188711/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨146, true, (40633/200000)⟩, ⟨58, true, (544987/1000000)⟩, ⟨479, true, (88473/500000)⟩, ⟨47, true, (167763/500000)⟩, ⟨136, true, (175249/1000000)⟩, ⟨34, false, (176223/250000)⟩, ⟨457, true, (41603/200000)⟩, ⟨69, true, (188711/500000)⟩, ⟨359, true, (73503/500000)⟩, ⟨789, true, (114601/500000)⟩, ⟨489, true, (611/6250)⟩, ⟨148, true, (42861/200000)⟩, ⟨379, true, (213893/1000000)⟩, ⟨17, true, (142749/1000000)⟩, ⟨57, true, (88891/500000)⟩, ⟨137, true, (44437/250000)⟩, ⟨14, true, (103387/250000)⟩, ⟨345, true, (155151/1000000)⟩, ⟨469, true, (167067/1000000)⟩, ⟨36, true, (3253/20000)⟩, ⟨139, true, (238671/500000)⟩, ⟨349, true, (352513/1000000)⟩, ⟨18, true, (554379/1000000)⟩, ⟨34, true, (34183/100000)⟩, ⟨347, false, (29843/62500)⟩, ⟨37, true, (48909/125000)⟩, ⟨16, true, (368379/1000000)⟩, ⟨468, false, (48799/200000)⟩, ⟨146, false, (326747/1000000)⟩, ⟨178, false, (277047/1000000)⟩, ⟨478, true, (79003/500000)⟩, ⟨137, false, (309251/1000000)⟩, ⟨357, true, (63479/200000)⟩, ⟨156, true, (2561/6250)⟩, ⟨134, false, (153607/250000)⟩, ⟨149, true, (354429/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 28, 30, 32, 33, 38, 40, 41, 43, 44, 46, 48, 51, 52, 54, 57, 59, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 89, [17, 47, 54, 4, 57, 33, 28], ⟨358, true, (210667/1000000)⟩⟩, ⟨.polynomial 65, [24, 51, 18, 14, 64, 53, 32], ⟨45, true, (3337/10000)⟩⟩, ⟨.polynomial 66, [56, 15, 3, 54, 63, 52, 47], ⟨178, true, (130299/1000000)⟩⟩, ⟨.polynomial 90, [57, 18, 2, 55, 60, 53, 32], ⟨345, true, (80801/500000)⟩⟩, ⟨.polynomial 67, [39, 60, 24, 55, 25, 51, 38], ⟨689, true, (179253/1000000)⟩⟩, ⟨.polynomial 69, [24, 67, 63], ⟨34, true, (6973/20000)⟩⟩, ⟨.polynomial 24, [20, 19, 56], ⟨15, true, (413531/1000000)⟩⟩, ⟨.polynomial 70, [20, 66, 53], ⟨19, true, (328749/1000000)⟩⟩]
def state52 : List Endpoint := [⟨19, true, (328749/1000000)⟩, ⟨15, true, (413531/1000000)⟩, ⟨34, true, (6973/20000)⟩, ⟨689, true, (179253/1000000)⟩, ⟨345, true, (80801/500000)⟩, ⟨178, true, (130299/1000000)⟩, ⟨45, true, (3337/10000)⟩, ⟨358, true, (210667/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [68, 15, 3], ⟨89, true, (25987/40000)⟩⟩, ⟨.polynomial 98, [67, 13, 9], ⟨134, true, (235707/500000)⟩⟩, ⟨.polynomial 28, [68, 65, 28], ⟨349, true, (353067/1000000)⟩⟩, ⟨.polynomial 71, [43, 26, 61], ⟨135, true, (588143/1000000)⟩⟩, ⟨.polynomial 31, [18, 64, 62], ⟨145, true, (78803/200000)⟩⟩, ⟨.polynomial 111, [41, 40, 60], ⟨148, false, (238871/500000)⟩⟩, ⟨.polynomial 32, [66, 16, 60], ⟨149, true, (181473/500000)⟩⟩, ⟨.polynomial 72, [12, 61, 24], ⟨189, true, (452501/1000000)⟩⟩]
def state53 : List Endpoint := [⟨189, true, (452501/1000000)⟩, ⟨149, true, (181473/500000)⟩, ⟨148, false, (238871/500000)⟩, ⟨145, true, (78803/200000)⟩, ⟨135, true, (588143/1000000)⟩, ⟨349, true, (353067/1000000)⟩, ⟨134, true, (235707/500000)⟩, ⟨89, true, (25987/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 36, [9], ⟨13, true, (413531/1000000)⟩⟩, ⟨.polynomial 37, [4], ⟨134, false, (121197/200000)⟩⟩, ⟨.polynomial 37, [8], ⟨145, false, (264293/500000)⟩⟩, ⟨.polynomial 75, [15], ⟨135, false, (419199/500000)⟩⟩, ⟨.polynomial 75, [8], ⟨345, false, (411857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [26, 79, 83, 40, 14, 9, 8], ⟨156, true, (211101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 69, 82, 48, 20, 9, 76], ⟨456, true, (79953/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [66, 70, 83, 49, 26, 75, 53], ⟨467, true, (38689/250000)⟩⟩]
def state54 : List Endpoint := [⟨467, true, (38689/250000)⟩, ⟨456, true, (79953/500000)⟩, ⟨156, true, (211101/500000)⟩, ⟨345, false, (411857/1000000)⟩, ⟨135, false, (419199/500000)⟩, ⟨145, false, (264293/500000)⟩, ⟨134, false, (121197/200000)⟩, ⟨13, true, (413531/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [66, 70, 83, 37, 18, 14, 13], ⟨347, true, (376447/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [67, 71, 84, 38, 88, 13, 33], ⟨357, true, (5059/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [68, 72, 85, 39, 9, 66], ⟨137, false, (152573/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [69, 73, 86, 40, 46, 31, 82], ⟨367, true, (62797/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [70, 74, 87, 41, 26, 15, 81], ⟨457, true, (5231/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [71, 75, 88, 42, 90, 40, 39], ⟨478, true, (80829/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [72, 76, 89, 43, 52, 67], ⟨178, false, (274923/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [73, 77, 90, 44, 22, 15], ⟨789, true, (29563/125000)⟩⟩]
def state55 : List Endpoint := [⟨789, true, (29563/125000)⟩, ⟨178, false, (274923/1000000)⟩, ⟨478, true, (80829/500000)⟩, ⟨457, true, (5231/25000)⟩, ⟨367, true, (62797/500000)⟩, ⟨137, false, (152573/500000)⟩, ⟨357, true, (5059/15625)⟩, ⟨347, true, (376447/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨789, true, (29563/125000)⟩, ⟨178, false, (274923/1000000)⟩, ⟨478, true, (80829/500000)⟩, ⟨457, true, (5231/25000)⟩, ⟨367, true, (62797/500000)⟩, ⟨137, false, (152573/500000)⟩, ⟨357, true, (5059/15625)⟩, ⟨347, true, (376447/1000000)⟩, ⟨467, true, (38689/250000)⟩, ⟨456, true, (79953/500000)⟩, ⟨156, true, (211101/500000)⟩, ⟨345, false, (411857/1000000)⟩, ⟨135, false, (419199/500000)⟩, ⟨145, false, (264293/500000)⟩, ⟨134, false, (121197/200000)⟩, ⟨13, true, (413531/1000000)⟩, ⟨149, true, (181473/500000)⟩, ⟨148, false, (238871/500000)⟩, ⟨135, true, (588143/1000000)⟩, ⟨349, true, (353067/1000000)⟩, ⟨134, true, (235707/500000)⟩, ⟨89, true, (25987/40000)⟩, ⟨19, true, (328749/1000000)⟩, ⟨15, true, (413531/1000000)⟩, ⟨34, true, (6973/20000)⟩, ⟨689, true, (179253/1000000)⟩, ⟨345, true, (80801/500000)⟩, ⟨178, true, (130299/1000000)⟩, ⟨146, true, (40633/200000)⟩, ⟨136, true, (175249/1000000)⟩, ⟨359, true, (73503/500000)⟩, ⟨379, true, (213893/1000000)⟩, ⟨14, true, (103387/250000)⟩, ⟨18, true, (554379/1000000)⟩, ⟨347, false, (29843/62500)⟩, ⟨37, true, (48909/125000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 36, 40, 44, 48, 54, 56, 57, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [14, 28, 29, 57, 19, 16], ⟨469, true, (174071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [35, 9, 5, 58, 25, 36], ⟨36, true, (167913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [36, 10, 6, 59, 16, 53], ⟨146, false, (77613/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [41, 28, 57, 58, 18, 36, 25], ⟨16, true, (76237/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 53, 55, 7, 28, 66, 19], ⟨37, true, (203091/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [18, 54, 56, 8, 37, 28], ⟨17, true, (145517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 55, 57, 9, 17, 20], ⟨347, false, (465213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [20, 56, 58, 10, 27, 25], ⟨137, true, (186419/1000000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (186419/1000000)⟩, ⟨347, false, (465213/1000000)⟩, ⟨17, true, (145517/1000000)⟩, ⟨37, true, (203091/500000)⟩, ⟨16, true, (76237/200000)⟩, ⟨146, false, (77613/250000)⟩, ⟨36, true, (167913/1000000)⟩, ⟨469, true, (174071/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [21, 57, 59, 11, 27, 38, 47], ⟨379, false, (179609/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [22, 58, 60, 12, 22], ⟨457, false, (171293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [23, 59, 61, 13, 62, 47], ⟨479, false, (43987/125000)⟩⟩, ⟨.polynomial 76, [9, 72, 68], ⟨34, true, (353913/1000000)⟩⟩, ⟨.polynomial 42, [8, 71, 58], ⟨18, true, (113437/200000)⟩⟩, ⟨.polynomial 0, [7, 71, 58], ⟨19, true, (331517/1000000)⟩⟩, ⟨.polynomial 44, [71, 68, 13], ⟨349, true, (360071/1000000)⟩⟩, ⟨.polynomial 45, [21, 7, 64], ⟨135, true, (120639/200000)⟩⟩]
def state57 : List Endpoint := [⟨135, true, (120639/200000)⟩, ⟨349, true, (360071/1000000)⟩, ⟨19, true, (331517/1000000)⟩, ⟨18, true, (113437/200000)⟩, ⟨34, true, (353913/1000000)⟩, ⟨479, false, (43987/125000)⟩, ⟨457, false, (171293/500000)⟩, ⟨379, false, (179609/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [8, 47, 61], ⟨139, true, (7708/15625)⟩⟩, ⟨.polynomial 47, [20, 68, 66], ⟨145, true, (9881/25000)⟩⟩, ⟨.polynomial 80, [45, 63, 18], ⟨189, true, (459803/1000000)⟩⟩, ⟨.polynomial 81, [7, 2, 34, 4, 33], ⟨39, true, (21353/40000)⟩⟩, ⟨.polynomial 51, [8, 24, 15, 77, 13], ⟨36, true, (35349/200000)⟩⟩, ⟨.polynomial 112, [9, 3, 53, 47, 35], ⟨45, true, (68223/200000)⟩⟩, ⟨.polynomial 106, [10, 38, 54, 7, 36], ⟨49, true, (457697/1000000)⟩⟩, ⟨.polynomial 3, [43, 76, 79, 5, 40], ⟨345, true, (168707/1000000)⟩⟩]
def state58 : List Endpoint := [⟨345, true, (168707/1000000)⟩, ⟨49, true, (457697/1000000)⟩, ⟨45, true, (68223/200000)⟩, ⟨36, true, (35349/200000)⟩, ⟨39, true, (21353/40000)⟩, ⟨189, true, (459803/1000000)⟩, ⟨145, true, (9881/25000)⟩, ⟨139, true, (7708/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 107, [81, 40, 9, 52, 38], ⟨469, true, (176419/1000000)⟩⟩, ⟨.polynomial 53, [40, 41, 11, 45, 64], ⟨14, true, (27751/62500)⟩⟩, ⟨.polynomial 7, [46, 75, 10, 77, 39], ⟨137, true, (189067/1000000)⟩⟩, ⟨.polynomial 95, [88, 37, 23, 36, 24], ⟨56, true, (161407/500000)⟩⟩, ⟨.polynomial 54, [23, 75, 86, 34, 19], ⟨57, true, (94491/500000)⟩⟩, ⟨.polynomial 55, [24, 74, 87, 2, 20], ⟨17, true, (154107/1000000)⟩⟩, ⟨.polynomial 55, [25, 75, 88, 3, 66], ⟨379, true, (223753/1000000)⟩⟩, ⟨.polynomial 56, [38, 80, 37, 82, 21], ⟨137, true, (38017/200000)⟩⟩]
def state59 : List Endpoint := [⟨137, true, (38017/200000)⟩, ⟨379, true, (223753/1000000)⟩, ⟨17, true, (154107/1000000)⟩, ⟨57, true, (94491/500000)⟩, ⟨56, true, (161407/500000)⟩, ⟨137, true, (189067/1000000)⟩, ⟨14, true, (27751/62500)⟩, ⟨469, true, (176419/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨137, true, (38017/200000)⟩, ⟨379, true, (223753/1000000)⟩, ⟨17, true, (154107/1000000)⟩, ⟨57, true, (94491/500000)⟩, ⟨56, true, (161407/500000)⟩, ⟨14, true, (27751/62500)⟩, ⟨469, true, (176419/1000000)⟩, ⟨345, true, (168707/1000000)⟩, ⟨49, true, (457697/1000000)⟩, ⟨45, true, (68223/200000)⟩, ⟨36, true, (35349/200000)⟩, ⟨39, true, (21353/40000)⟩, ⟨189, true, (459803/1000000)⟩, ⟨145, true, (9881/25000)⟩, ⟨139, true, (7708/15625)⟩, ⟨135, true, (120639/200000)⟩, ⟨349, true, (360071/1000000)⟩, ⟨19, true, (331517/1000000)⟩, ⟨18, true, (113437/200000)⟩, ⟨479, false, (43987/125000)⟩, ⟨379, false, (179609/500000)⟩, ⟨347, false, (465213/1000000)⟩, ⟨37, true, (203091/500000)⟩, ⟨16, true, (76237/200000)⟩, ⟨146, false, (77613/250000)⟩, ⟨178, false, (274923/1000000)⟩, ⟨478, true, (80829/500000)⟩, ⟨137, false, (152573/500000)⟩, ⟨357, true, (5059/15625)⟩, ⟨347, true, (376447/1000000)⟩, ⟨156, true, (211101/500000)⟩, ⟨135, false, (419199/500000)⟩, ⟨134, false, (121197/200000)⟩, ⟨13, true, (413531/1000000)⟩, ⟨149, true, (181473/500000)⟩, ⟨89, true, (25987/40000)⟩, ⟨359, true, (73503/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 27, 28, 29, 33, 34, 37, 38, 39, 42, 44, 46, 47, 48, 53, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 108, [29, 44, 1, 50, 27], ⟨479, true, (45731/250000)⟩⟩, ⟨.polynomial 85, [12, 47, 58, 37, 21], ⟨59, true, (22033/125000)⟩⟩, ⟨.polynomial 104, [59, 14, 37, 46, 42], ⟨789, true, (23807/100000)⟩⟩, ⟨.polynomial 58, [19, 49, 4, 54, 22], ⟨359, true, (77147/500000)⟩⟩, ⟨.polynomial 86, [38, 14, 18, 64, 20, 27, 36], ⟨69, true, (408063/1000000)⟩⟩, ⟨.polynomial 12, [18, 62, 53, 13, 55, 3, 45], ⟨457, true, (44169/200000)⟩⟩, ⟨.polynomial 105, [45, 38, 24, 22, 23, 61, 18], ⟨34, false, (321969/500000)⟩⟩, ⟨.polynomial 88, [25, 60, 19, 17, 24, 61, 46], ⟨136, true, (7523/40000)⟩⟩]
def state60 : List Endpoint := [⟨136, true, (7523/40000)⟩, ⟨34, false, (321969/500000)⟩, ⟨457, true, (44169/200000)⟩, ⟨69, true, (408063/1000000)⟩, ⟨359, true, (77147/500000)⟩, ⟨789, true, (23807/100000)⟩, ⟨59, true, (22033/125000)⟩, ⟨479, true, (45731/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 110, [41, 7, 25, 37, 19, 58, 46], ⟨47, true, (362447/1000000)⟩⟩, ⟨.polynomial 64, [38, 56, 10, 22, 25, 57, 40], ⟨479, true, (187181/1000000)⟩⟩, ⟨.polynomial 96, [19, 55, 62, 33, 69, 40, 34], ⟨58, true, (595803/1000000)⟩⟩, ⟨.polynomial 96, [20, 56, 63, 34, 70, 41, 53], ⟨146, true, (211031/1000000)⟩⟩, ⟨.polynomial 89, [19, 57, 64, 4, 67, 42, 36], ⟨358, true, (116677/500000)⟩⟩, ⟨.polynomial 66, [65, 15, 2, 63, 72, 61, 56], ⟨178, true, (138679/1000000)⟩⟩, ⟨.polynomial 90, [66, 14, 1, 64, 69, 62, 39], ⟨345, true, (174699/1000000)⟩⟩, ⟨.polynomial 20, [0, 60, 28, 69, 30, 64, 47], ⟨568, true, (180039/1000000)⟩⟩]
def state61 : List Endpoint := [⟨568, true, (180039/1000000)⟩, ⟨345, true, (174699/1000000)⟩, ⟨178, true, (138679/1000000)⟩, ⟨358, true, (116677/500000)⟩, ⟨146, true, (211031/1000000)⟩, ⟨58, true, (595803/1000000)⟩, ⟨479, true, (187181/1000000)⟩, ⟨47, true, (362447/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [50, 70, 30, 65, 32, 61, 48], ⟨689, true, (46667/250000)⟩⟩, ⟨.polynomial 69, [27, 77, 73], ⟨34, true, (72549/200000)⟩⟩, ⟨.polynomial 24, [21, 20, 66], ⟨15, true, (436089/1000000)⟩⟩, ⟨.polynomial 70, [21, 76, 63], ⟨19, true, (340107/1000000)⟩⟩, ⟨.polynomial 27, [78, 15, 3], ⟨89, true, (687731/1000000)⟩⟩, ⟨.polynomial 98, [77, 13, 9], ⟨134, true, (246053/500000)⟩⟩, ⟨.polynomial 28, [78, 75, 28], ⟨349, true, (362419/1000000)⟩⟩, ⟨.polynomial 71, [51, 23, 71], ⟨135, true, (606861/1000000)⟩⟩]
def state62 : List Endpoint := [⟨135, true, (606861/1000000)⟩, ⟨349, true, (362419/1000000)⟩, ⟨134, true, (246053/500000)⟩, ⟨89, true, (687731/1000000)⟩, ⟨19, true, (340107/1000000)⟩, ⟨15, true, (436089/1000000)⟩, ⟨34, true, (72549/200000)⟩, ⟨689, true, (46667/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 30, [24, 25, 68], ⟨139, true, (253419/500000)⟩⟩, ⟨.polynomial 31, [19, 75, 73], ⟨145, true, (81369/200000)⟩⟩, ⟨.polynomial 32, [76, 16, 70], ⟨149, true, (373181/1000000)⟩⟩, ⟨.polynomial 72, [13, 71, 24], ⟨189, true, (469749/1000000)⟩⟩, ⟨.polynomial 36, [9], ⟨13, true, (436089/1000000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (118631/200000)⟩⟩, ⟨.polynomial 37, [8], ⟨145, false, (253947/500000)⟩⟩, ⟨.polynomial 75, [16], ⟨135, false, (825301/1000000)⟩⟩]
def state63 : List Endpoint := [⟨135, false, (825301/1000000)⟩, ⟨145, false, (253947/500000)⟩, ⟨134, false, (118631/200000)⟩, ⟨13, true, (436089/1000000)⟩, ⟨189, true, (469749/1000000)⟩, ⟨149, true, (373181/1000000)⟩, ⟨145, true, (81369/200000)⟩, ⟨139, true, (253419/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨135, false, (825301/1000000)⟩, ⟨145, false, (253947/500000)⟩, ⟨134, false, (118631/200000)⟩, ⟨13, true, (436089/1000000)⟩, ⟨189, true, (469749/1000000)⟩, ⟨149, true, (373181/1000000)⟩, ⟨145, true, (81369/200000)⟩, ⟨139, true, (253419/500000)⟩, ⟨135, true, (606861/1000000)⟩, ⟨349, true, (362419/1000000)⟩, ⟨134, true, (246053/500000)⟩, ⟨89, true, (687731/1000000)⟩, ⟨19, true, (340107/1000000)⟩, ⟨15, true, (436089/1000000)⟩, ⟨34, true, (72549/200000)⟩, ⟨689, true, (46667/250000)⟩, ⟨568, true, (180039/1000000)⟩, ⟨178, true, (138679/1000000)⟩, ⟨146, true, (211031/1000000)⟩, ⟨47, true, (362447/1000000)⟩, ⟨136, true, (7523/40000)⟩, ⟨34, false, (321969/500000)⟩, ⟨457, true, (44169/200000)⟩, ⟨69, true, (408063/1000000)⟩, ⟨359, true, (77147/500000)⟩, ⟨59, true, (22033/125000)⟩, ⟨379, true, (223753/1000000)⟩, ⟨17, true, (154107/1000000)⟩, ⟨57, true, (94491/500000)⟩, ⟨56, true, (161407/500000)⟩, ⟨14, true, (27751/62500)⟩, ⟨36, true, (35349/200000)⟩, ⟨18, true, (113437/200000)⟩, ⟨347, false, (465213/1000000)⟩, ⟨37, true, (203091/500000)⟩, ⟨16, true, (76237/200000)⟩, ⟨478, true, (80829/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 36, 37, 42, 50, 53, 54, 55, 58, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 75, [8], ⟨345, false, (393139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [22, 55, 59, 32, 14, 9, 7], ⟨156, true, (87991/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [23, 56, 60, 33, 27, 26, 51], ⟨569, true, (113877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [24, 57, 61, 34, 15, 10, 8], ⟨169, true, (23329/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [45, 47, 60, 39, 23, 52, 40], ⟨467, true, (32207/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [45, 47, 60, 32, 19, 15, 14], ⟨347, true, (390317/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [46, 48, 61, 33, 65, 14, 30], ⟨357, true, (331953/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [47, 49, 62, 34, 38, 27, 58], ⟨367, true, (131371/1000000)⟩⟩]
def state64 : List Endpoint := [⟨367, true, (131371/1000000)⟩, ⟨357, true, (331953/1000000)⟩, ⟨347, true, (390317/1000000)⟩, ⟨467, true, (32207/200000)⟩, ⟨169, true, (23329/62500)⟩, ⟨569, true, (113877/1000000)⟩, ⟨156, true, (87991/200000)⟩, ⟨345, false, (393139/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [48, 50, 63, 35, 37, 6, 5], ⟨567, true, (5717/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [49, 51, 64, 36, 32, 5], ⟨679, true, (20957/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [50, 52, 65, 37, 21, 14], ⟨789, true, (248371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [13, 29, 31, 65, 20, 16], ⟨469, true, (3749/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [45, 7, 4, 66, 26, 46], ⟨36, true, (91817/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [50, 28, 64, 65, 16, 45, 25], ⟨16, true, (396679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 60, 62, 36, 28, 73, 17], ⟨37, true, (212601/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [16, 61, 63, 37, 45, 28], ⟨17, true, (32231/200000)⟩⟩]
def state65 : List Endpoint := [⟨17, true, (32231/200000)⟩, ⟨37, true, (212601/500000)⟩, ⟨16, true, (396679/1000000)⟩, ⟨36, true, (91817/500000)⟩, ⟨469, true, (3749/20000)⟩, ⟨789, true, (248371/1000000)⟩, ⟨679, true, (20957/125000)⟩, ⟨567, true, (5717/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 62, 64, 38, 15, 18], ⟨347, false, (447919/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 63, 65, 39, 27, 25], ⟨137, true, (20123/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [19, 64, 66, 40, 27, 42, 56], ⟨379, false, (68539/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [20, 65, 67, 41, 20], ⟨457, false, (160947/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [21, 66, 68, 42, 38, 18], ⟨167, true, (119201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [22, 67, 69, 43, 68, 37, 64], ⟨678, true, (108937/1000000)⟩⟩, ⟨.polynomial 76, [9, 80, 76], ⟨34, true, (184817/500000)⟩⟩, ⟨.polynomial 41, [51, 7, 69], ⟨15, true, (443137/1000000)⟩⟩]
def state66 : List Endpoint := [⟨15, true, (443137/1000000)⟩, ⟨34, true, (184817/500000)⟩, ⟨678, true, (108937/1000000)⟩, ⟨167, true, (119201/1000000)⟩, ⟨457, false, (160947/500000)⟩, ⟨379, false, (68539/200000)⟩, ⟨137, true, (20123/100000)⟩, ⟨347, false, (447919/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨15, true, (443137/1000000)⟩, ⟨34, true, (184817/500000)⟩, ⟨678, true, (108937/1000000)⟩, ⟨167, true, (119201/1000000)⟩, ⟨457, false, (160947/500000)⟩, ⟨379, false, (68539/200000)⟩, ⟨137, true, (20123/100000)⟩, ⟨347, false, (447919/1000000)⟩, ⟨17, true, (32231/200000)⟩, ⟨37, true, (212601/500000)⟩, ⟨16, true, (396679/1000000)⟩, ⟨469, true, (3749/20000)⟩, ⟨789, true, (248371/1000000)⟩, ⟨679, true, (20957/125000)⟩, ⟨567, true, (5717/25000)⟩, ⟨367, true, (131371/1000000)⟩, ⟨357, true, (331953/1000000)⟩, ⟨347, true, (390317/1000000)⟩, ⟨345, false, (393139/1000000)⟩, ⟨135, false, (825301/1000000)⟩, ⟨145, false, (253947/500000)⟩, ⟨134, false, (118631/200000)⟩, ⟨13, true, (436089/1000000)⟩, ⟨149, true, (373181/1000000)⟩, ⟨145, true, (81369/200000)⟩, ⟨134, true, (246053/500000)⟩, ⟨178, true, (138679/1000000)⟩, ⟨146, true, (211031/1000000)⟩, ⟨359, true, (77147/500000)⟩, ⟨379, true, (223753/1000000)⟩, ⟨14, true, (27751/62500)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27, 29, 30, 34, 41, 42, 48, 50, 54, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 42, [10, 46, 34], ⟨18, true, (582679/1000000)⟩⟩, ⟨.polynomial 0, [9, 46, 34], ⟨19, true, (69431/200000)⟩⟩, ⟨.polynomial 43, [9, 46, 17], ⟨467, false, (55887/250000)⟩⟩, ⟨.polynomial 44, [47, 45, 14], ⟨349, true, (7469/20000)⟩⟩, ⟨.polynomial 45, [20, 10, 41], ⟨135, true, (626183/1000000)⟩⟩, ⟨.polynomial 78, [11, 34, 38], ⟨139, true, (517983/1000000)⟩⟩, ⟨.polynomial 79, [43, 20, 9], ⟨156, true, (440881/1000000)⟩⟩, ⟨.polynomial 50, [10, 40, 20], ⟨169, true, (379857/1000000)⟩⟩]
def state67 : List Endpoint := [⟨169, true, (379857/1000000)⟩, ⟨156, true, (440881/1000000)⟩, ⟨139, true, (517983/1000000)⟩, ⟨135, true, (626183/1000000)⟩, ⟨349, true, (7469/20000)⟩, ⟨467, false, (55887/250000)⟩, ⟨19, true, (69431/200000)⟩, ⟨18, true, (582679/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 80, [34, 41, 20], ⟨189, true, (9601/20000)⟩⟩, ⟨.polynomial 81, [10, 3, 31, 5, 30], ⟨39, true, (11947/20000)⟩⟩, ⟨.polynomial 51, [11, 25, 19, 54, 17], ⟨36, true, (196693/1000000)⟩⟩, ⟨.polynomial 106, [12, 34, 41, 7, 32], ⟨49, true, (102421/200000)⟩⟩, ⟨.polynomial 101, [55, 52, 8, 53, 30], ⟨489, true, (55171/500000)⟩⟩, ⟨.polynomial 107, [57, 36, 9, 40, 34], ⟨469, true, (1531/8000)⟩⟩, ⟨.polynomial 7, [39, 51, 9, 53, 34], ⟨137, true, (6399/31250)⟩⟩, ⟨.polynomial 113, [42, 52, 54, 8, 35], ⟨167, true, (119371/1000000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (119371/1000000)⟩, ⟨137, true, (6399/31250)⟩, ⟨469, true, (1531/8000)⟩, ⟨489, true, (55171/500000)⟩, ⟨49, true, (102421/200000)⟩, ⟨36, true, (196693/1000000)⟩, ⟨39, true, (11947/20000)⟩, ⟨189, true, (9601/20000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 114, [60, 18, 31, 54, 13], ⟨368, true, (24993/250000)⟩⟩, ⟨.polynomial 55, [26, 50, 62, 2, 22], ⟨17, true, (2137/12500)⟩⟩, ⟨.polynomial 56, [35, 55, 34, 57, 22], ⟨137, true, (104337/500000)⟩⟩, ⟨.polynomial 85, [9, 54, 64, 47, 24], ⟨59, true, (203979/1000000)⟩⟩, ⟨.polynomial 86, [43, 9, 14, 68, 16, 30, 41], ⟨69, true, (454711/1000000)⟩⟩, ⟨.polynomial 115, [16, 66, 58, 11, 2, 1, 53], ⟨357, true, (72151/200000)⟩⟩, ⟨.polynomial 12, [46, 67, 59, 10, 61, 2, 54], ⟨457, true, (240957/1000000)⟩⟩, ⟨.polynomial 13, [16, 68, 7, 3, 60, 2, 55], ⟨567, true, (62089/250000)⟩⟩]
def state69 : List Endpoint := [⟨567, true, (62089/250000)⟩, ⟨457, true, (240957/1000000)⟩, ⟨357, true, (72151/200000)⟩, ⟨69, true, (454711/1000000)⟩, ⟨59, true, (203979/1000000)⟩, ⟨137, true, (104337/500000)⟩, ⟨17, true, (2137/12500)⟩, ⟨368, true, (24993/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨567, true, (62089/250000)⟩, ⟨457, true, (240957/1000000)⟩, ⟨357, true, (72151/200000)⟩, ⟨137, true, (104337/500000)⟩, ⟨17, true, (2137/12500)⟩, ⟨368, true, (24993/250000)⟩, ⟨167, true, (119371/1000000)⟩, ⟨469, true, (1531/8000)⟩, ⟨489, true, (55171/500000)⟩, ⟨36, true, (196693/1000000)⟩, ⟨39, true, (11947/20000)⟩, ⟨189, true, (9601/20000)⟩, ⟨169, true, (379857/1000000)⟩, ⟨349, true, (7469/20000)⟩, ⟨19, true, (69431/200000)⟩, ⟨18, true, (582679/1000000)⟩, ⟨15, true, (443137/1000000)⟩, ⟨34, true, (184817/500000)⟩, ⟨16, true, (396679/1000000)⟩, ⟨135, false, (825301/1000000)⟩, ⟨145, false, (253947/500000)⟩, ⟨145, true, (81369/200000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 20, 22, 23, 24, 25, 34, 43, 44, 48, 55, 56, 57, 58, 60, 61, 63, 66, 68, 69, 71, 72] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 88, [15, 29, 11, 9, 14, 5, 22], ⟨136, true, (52287/250000)⟩⟩, ⟨.polynomial 116, [18, 27, 14, 17, 11, 22, 20], ⟨49, true, (107329/200000)⟩⟩, ⟨.polynomial 117, [34, 14, 10, 20, 0, 27, 24], ⟨146, true, (14237/62500)⟩⟩, ⟨.polynomial 69, [12, 36, 33], ⟨34, true, (382693/1000000)⟩⟩, ⟨.polynomial 98, [34, 3, 1], ⟨134, true, (26497/50000)⟩⟩, ⟨.polynomial 28, [35, 34, 12], ⟨349, true, (3019/8000)⟩⟩, ⟨.polynomial 71, [8, 9, 33], ⟨135, true, (662429/1000000)⟩⟩, ⟨.polynomial 31, [8, 35, 34], ⟨145, true, (426957/1000000)⟩⟩]
def state70 : List Endpoint := [⟨145, true, (426957/1000000)⟩, ⟨135, true, (662429/1000000)⟩, ⟨349, true, (3019/8000)⟩, ⟨134, true, (26497/50000)⟩, ⟨34, true, (382693/1000000)⟩, ⟨146, true, (14237/62500)⟩, ⟨49, true, (107329/200000)⟩, ⟨136, true, (52287/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 33, [35, 8, 14], ⟨156, true, (460727/1000000)⟩⟩, ⟨.polynomial 35, [0, 29], ⟨146, true, (231987/1000000)⟩⟩, ⟨.polynomial 37, [2], ⟨134, false, (573043/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨145, false, (23503/50000)⟩⟩, ⟨.polynomial 75, [5], ⟨345, false, (337571/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [36, 37, 44, 17, 9, 8, 7], ⟨347, true, (411253/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [37, 38, 45, 18, 23, 13, 43], ⟨367, true, (140173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,7, false⟩, [4, 5, 14, 45, 1, 43], ⟨467, true, (90791/500000)⟩⟩]
def state71 : List Endpoint := [⟨467, true, (90791/500000)⟩, ⟨367, true, (140173/1000000)⟩, ⟨347, true, (411253/1000000)⟩, ⟨345, false, (337571/1000000)⟩, ⟨145, false, (23503/50000)⟩, ⟨134, false, (573043/1000000)⟩, ⟨146, true, (231987/1000000)⟩, ⟨156, true, (460727/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨467, true, (90791/500000)⟩, ⟨367, true, (140173/1000000)⟩, ⟨345, false, (337571/1000000)⟩, ⟨145, false, (23503/50000)⟩, ⟨134, false, (573043/1000000)⟩, ⟨457, true, (240957/1000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 3, 4, 5, 17, 43, 44, 46] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [3, 6, 7, 5, 2, 4], ⟨347, false, (413081/1000000)⟩⟩, ⟨.polynomial 43, [9, 2, 1], ⟨347, true, (82951/200000)⟩⟩]
def state72 : List Endpoint := [⟨347, true, (82951/200000)⟩, ⟨347, false, (413081/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 0) (u := 1) (low := (82951/200000)) (high := (413081/1000000))
    hstate72 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmm
