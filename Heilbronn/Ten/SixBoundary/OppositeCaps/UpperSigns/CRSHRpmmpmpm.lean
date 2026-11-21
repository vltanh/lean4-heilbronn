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

/-! The scalar contradiction of the CR/SH route Rpmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmpm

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

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (3,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 2, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩]) ht5 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (9,2,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (76042307598799/251000000000000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (76042307598799/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-76042307598799/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (261241060287/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-261241060287/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,1,7⟩
def clause : Clause := [[(-1,[49, 179]), (1,[19, 479]), (-1,[79, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(1,[19, 789]), (-1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (-1,[157, 49]), (-1,[147, 59]), (1,[457, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 9 0 3 6 8
def clause : Clause := [[(-1,[36, 489]), (-1,[368, 49]), (-1,[68, 349]), (1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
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
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [[(-1,[38, 149]), (-1,[389, 14]), (1,[89, 134]), (-1,[39, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (1,[789, 135]), (-1,[389, 157]), (-1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 9 5 1 7 8
def clause : Clause := [[(-1,[157, 89]), (-1,[178, 59]), (1,[578, 19]), (-1,[158, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(-1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,0,1,6,8⟩
def clause : Clause := [[(-1,[14, 468]), (-1,[46, 148]), (1,[48, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,4,6,7,8⟩
def clause : Clause := [[(-1,[346, 378]), (1,[347, 368]), (-1,[348, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [[(-1,[46, 478]), (-1,[47, 468]), (1,[48, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [[(-1,[14, 168]), (-1,[16, 148]), (1,[18, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [[(1,[146, 189]), (-1,[148, 169]), (-1,[149, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (-1,[68, 169]), (1,[69, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨9,0,3,1,7⟩
def clause : Clause := [[(-1,[39, 179]), (1,[19, 379]), (-1,[79, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 7 4 1 6 8
def clause : Clause := [[(1,[146, 78]), (-1,[168, 47]), (-1,[468, 17]), (-1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 9 3 5 1 7
def clause : Clause := [[(-1,[135, 79]), (-1,[157, 39]), (-1,[137, 59]), (1,[357, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 3 4 0 1 7 9
def clause : Clause := [[(-1,[17, 349]), (-1,[179, 34]), (-1,[79, 134]), (1,[19, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(-1,[18, 369]), (-1,[189, 36]), (1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 7 4 1 8 9
def clause : Clause := [[(-1,[148, 379]), (1,[189, 347]), (-1,[489, 137]), (-1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 9 4 1 6 8
def clause : Clause := [[(1,[146, 389]), (-1,[168, 349]), (-1,[468, 139]), (-1,[148, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 4 1 0 6 8 9
def clause : Clause := [[(-1,[68, 149]), (-1,[689, 14]), (1,[89, 146]), (-1,[69, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 5 1 0 3 7 9
def clause : Clause := [[(-1,[37, 159]), (1,[379, 15]), (-1,[79, 135]), (-1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 1 0 3 8 9
def clause : Clause := [[(-1,[38, 159]), (-1,[389, 15]), (1,[89, 135]), (-1,[39, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (-1,[134, 79]), (1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (1,[146, 89]), (-1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C81.terms (by
      have h := p.upper_area.2
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 53, 22], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [3, 34, 29], ⟨457, false, (387433/1000000)⟩⟩, ⟨.polynomial 2, [67, 61, 66, 64, 22], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [65, 58, 0, 60, 17], ⟨39, true, (59817/250000)⟩⟩, ⟨.polynomial 4, [49, 39, 46, 40, 13], ⟨148, true, (69757/500000)⟩⟩, ⟨.polynomial 5, [67, 41, 64, 51, 11], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 6, [52, 32, 46, 40, 8], ⟨359, true, (105933/1000000)⟩⟩, ⟨.polynomial 7, [71, 39, 62, 58, 17], ⟨14, true, (127193/500000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (127193/500000)⟩, ⟨359, true, (105933/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨39, true, (59817/250000)⟩, ⟨13, true, (54497/500000)⟩, ⟨457, false, (387433/1000000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 36, 58, 41, 10], ⟨127, true, (29791/250000)⟩⟩, ⟨.polynomial 9, [54, 37, 49, 42, 11], ⟨137, true, (155083/1000000)⟩⟩, ⟨.polynomial 10, [6, 42, 65, 51, 13], ⟨49, true, (5239/25000)⟩⟩, ⟨.polynomial 11, [7, 32, 66, 48, 14], ⟨89, true, (5239/25000)⟩⟩, ⟨.polynomial 12, [1, 34, 65, 44, 25], ⟨479, true, (52417/500000)⟩⟩, ⟨.polynomial 13, [66, 34, 1, 35, 26], ⟨789, true, (52417/500000)⟩⟩, ⟨.polynomial 14, [50, 67, 42, 3, 47, 71, 27], ⟨457, true, (12479/100000)⟩⟩, ⟨.polynomial 15, [40, 12, 68, 55, 72, 5, 18], ⟨57, true, (106983/1000000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (106983/1000000)⟩, ⟨457, true, (12479/100000)⟩, ⟨789, true, (52417/500000)⟩, ⟨479, true, (52417/500000)⟩, ⟨89, true, (5239/25000)⟩, ⟨49, true, (5239/25000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 54, 48, 68, 64, 60, 27], ⟨136, true, (52511/500000)⟩⟩, ⟨.polynomial 17, [42, 68, 64, 53, 66, 50, 18], ⟨257, true, (131563/1000000)⟩⟩, ⟨.polynomial 18, [15, 5, 73, 61, 14, 51, 21], ⟨47, true, (80811/500000)⟩⟩, ⟨.polynomial 19, [81, 51, 78, 60, 16, 53, 25], ⟨49, true, (10759/40000)⟩⟩, ⟨.polynomial 20, [81, 49, 59, 0, 74, 61, 37], ⟨469, true, (52979/500000)⟩⟩, ⟨.polynomial 21, [77, 45, 43, 79, 74, 48, 34], ⟨578, true, (126837/1000000)⟩⟩, ⟨.polynomial 22, [68, 76, 16, 61, 84, 53, 41], ⟨568, true, (6057/62500)⟩⟩, ⟨.polynomial 23, [63, 77, 82, 62, 20, 0, 41], ⟨168, true, (48927/500000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (48927/500000)⟩, ⟨568, true, (6057/62500)⟩, ⟨578, true, (126837/1000000)⟩, ⟨469, true, (52979/500000)⟩, ⟨49, true, (10759/40000)⟩, ⟨47, true, (80811/500000)⟩, ⟨257, true, (131563/1000000)⟩, ⟨136, true, (52511/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [70, 0, 60, 63, 64, 55, 32], ⟨568, true, (12449/125000)⟩⟩, ⟨.polynomial 25, [87, 47, 65, 78, 22, 50, 39], ⟨379, true, (164631/1000000)⟩⟩, ⟨.polynomial 26, [72, 48, 62, 0, 71, 51, 32], ⟨479, true, (110769/1000000)⟩⟩, ⟨.polynomial 27, [89, 48, 86, 64, 24, 51, 33], ⟨89, true, (10759/40000)⟩⟩, ⟨.polynomial 28, [12, 84, 56], ⟨15, true, (292983/1000000)⟩⟩, ⟨.polynomial 29, [11, 20, 57], ⟨125, true, (343727/1000000)⟩⟩, ⟨.polynomial 30, [74, 68, 9], ⟨349, true, (145979/500000)⟩⟩, ⟨.polynomial 31, [14, 70, 7], ⟨138, true, (73969/250000)⟩⟩]
def state3 : List Endpoint := [⟨138, true, (73969/250000)⟩, ⟨349, true, (145979/500000)⟩, ⟨125, true, (343727/1000000)⟩, ⟨15, true, (292983/1000000)⟩, ⟨89, true, (10759/40000)⟩, ⟨479, true, (110769/1000000)⟩, ⟨379, true, (164631/1000000)⟩, ⟨568, true, (12449/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 6, 54], ⟨139, true, (206357/500000)⟩⟩, ⟨.polynomial 33, [18, 66, 61], ⟨145, true, (31079/100000)⟩⟩, ⟨.polynomial 34, [67, 7, 56], ⟨149, true, (296769/1000000)⟩⟩, ⟨.polynomial 35, [63, 13, 58], ⟨158, true, (312837/1000000)⟩⟩, ⟨.polynomial 36, [59, 58, 22], ⟨189, true, (145417/500000)⟩⟩, ⟨.polynomial 37, [99, 54], ⟨58, true, (119193/500000)⟩⟩, ⟨.polynomial 38, [9], ⟨13, true, (292983/1000000)⟩⟩, ⟨.polynomial 39, [5], ⟨134, false, (68921/100000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (68921/100000)⟩, ⟨13, true, (292983/1000000)⟩, ⟨58, true, (119193/500000)⟩, ⟨189, true, (145417/500000)⟩, ⟨158, true, (312837/1000000)⟩, ⟨149, true, (296769/1000000)⟩, ⟨145, true, (31079/100000)⟩, ⟨139, true, (206357/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [59, 81, 96, 103, 104, 4], ⟨56, true, (63483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 82, 97, 104, 24, 86, 73], ⟨467, true, (135091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [61, 83, 98, 105, 24, 13, 73], ⟨469, true, (154979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [62, 84, 99, 106, 16, 85, 9], ⟨156, true, (335391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [63, 85, 100, 107, 103, 39, 70], ⟨569, true, (95137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 86, 101, 108, 103, 37, 70], ⟨167, true, (51631/500000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (51631/500000)⟩, ⟨569, true, (95137/1000000)⟩, ⟨156, true, (335391/1000000)⟩, ⟨469, true, (154979/1000000)⟩, ⟨467, true, (135091/1000000)⟩, ⟨56, true, (63483/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨167, true, (51631/500000)⟩, ⟨569, true, (95137/1000000)⟩, ⟨156, true, (335391/1000000)⟩, ⟨469, true, (154979/1000000)⟩, ⟨467, true, (135091/1000000)⟩, ⟨56, true, (63483/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (68921/100000)⟩, ⟨13, true, (292983/1000000)⟩, ⟨58, true, (119193/500000)⟩, ⟨189, true, (145417/500000)⟩, ⟨158, true, (312837/1000000)⟩, ⟨149, true, (296769/1000000)⟩, ⟨145, true, (31079/100000)⟩, ⟨139, true, (206357/500000)⟩, ⟨138, true, (73969/250000)⟩, ⟨349, true, (145979/500000)⟩, ⟨125, true, (343727/1000000)⟩, ⟨89, true, (10759/40000)⟩, ⟨379, true, (164631/1000000)⟩, ⟨568, true, (12449/125000)⟩, ⟨168, true, (48927/500000)⟩, ⟨49, true, (10759/40000)⟩, ⟨136, true, (52511/500000)⟩, ⟨57, true, (106983/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨14, true, (127193/500000)⟩, ⟨359, true, (105933/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨457, false, (387433/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 28, 31, 32, 38, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 76, 77, 79, 81, 82, 83, 85, 86, 87, 88, 90, 92, 93, 94, 95, 99, 100, 101, 102, 103, 104, 108, 109, 110, 111] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [44, 51, 73, 76, 79, 65, 28], ⟨357, true, (287783/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [45, 52, 74, 77, 10, 37], ⟨137, false, (331013/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [46, 53, 75, 78, 80, 26, 65], ⟨367, true, (95579/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [47, 54, 76, 79, 32, 17, 63], ⟨457, true, (164391/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [48, 55, 77, 80, 27, 17], ⟨479, true, (30349/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [49, 56, 78, 81, 10, 7, 6], ⟨567, true, (1919/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [50, 57, 79, 82, 16, 18, 59], ⟨578, true, (171369/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [51, 58, 80, 83, 26, 18], ⟨789, true, (120123/1000000)⟩⟩]
def state6 : List Endpoint := [⟨789, true, (120123/1000000)⟩, ⟨578, true, (171369/1000000)⟩, ⟨567, true, (1919/12500)⟩, ⟨479, true, (30349/250000)⟩, ⟨457, true, (164391/1000000)⟩, ⟨367, true, (95579/1000000)⟩, ⟨137, false, (331013/1000000)⟩, ⟨357, true, (287783/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [48, 11, 71, 75, 17, 35, 83], ⟨16, true, (52879/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [48, 65, 35, 8, 47, 46], ⟨378, false, (577921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 66, 36, 9, 76, 71, 40], ⟨478, true, (6767/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [47, 62, 31, 37, 20, 86], ⟨17, true, (25549/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 68, 71, 8, 92, 91, 21], ⟨37, true, (162903/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [48, 69, 72, 9, 84, 31], ⟨127, true, (7861/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 70, 73, 10, 55, 22], ⟨347, false, (108387/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [50, 71, 74, 11, 84, 54], ⟨357, false, (286081/500000)⟩⟩]
def state7 : List Endpoint := [⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨127, true, (7861/62500)⟩, ⟨37, true, (162903/500000)⟩, ⟨17, true, (25549/250000)⟩, ⟨478, true, (6767/62500)⟩, ⟨378, false, (577921/1000000)⟩, ⟨16, true, (52879/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [51, 72, 75, 12, 33, 44, 52], ⟨379, false, (20083/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [52, 73, 76, 13, 77, 51], ⟨479, false, (368813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 74, 77, 14, 76, 39, 40], ⟨678, true, (4773/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,9, true⟩, [53, 70, 14, 78, 26, 25], ⟨579, false, (41649/200000)⟩⟩, ⟨.polynomial 42, [45, 8, 76], ⟨15, true, (302179/1000000)⟩⟩, ⟨.polynomial 0, [9, 94, 72], ⟨19, true, (72049/250000)⟩⟩, ⟨.polynomial 43, [8, 92, 73], ⟨129, true, (9743/31250)⟩⟩, ⟨.polynomial 44, [90, 20, 27], ⟨347, true, (32367/100000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (32367/100000)⟩, ⟨129, true, (9743/31250)⟩, ⟨19, true, (72049/250000)⟩, ⟨15, true, (302179/1000000)⟩, ⟨579, false, (41649/200000)⟩, ⟨678, true, (4773/50000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨379, false, (20083/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (32367/100000)⟩, ⟨129, true, (9743/31250)⟩, ⟨19, true, (72049/250000)⟩, ⟨15, true, (302179/1000000)⟩, ⟨579, false, (41649/200000)⟩, ⟨678, true, (4773/50000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨379, false, (20083/50000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨37, true, (162903/500000)⟩, ⟨478, true, (6767/62500)⟩, ⟨378, false, (577921/1000000)⟩, ⟨16, true, (52879/200000)⟩, ⟨789, true, (120123/1000000)⟩, ⟨578, true, (171369/1000000)⟩, ⟨567, true, (1919/12500)⟩, ⟨479, true, (30349/250000)⟩, ⟨457, true, (164391/1000000)⟩, ⟨367, true, (95579/1000000)⟩, ⟨137, false, (331013/1000000)⟩, ⟨357, true, (287783/1000000)⟩, ⟨167, true, (51631/500000)⟩, ⟨469, true, (154979/1000000)⟩, ⟨134, false, (68921/100000)⟩, ⟨13, true, (292983/1000000)⟩, ⟨139, true, (206357/500000)⟩, ⟨138, true, (73969/250000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨457, false, (387433/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 32, 33, 39, 40, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 101, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [63, 60, 23], ⟨349, true, (340979/1000000)⟩⟩, ⟨.polynomial 46, [22, 29, 54], ⟨135, true, (267933/500000)⟩⟩, ⟨.polynomial 47, [21, 63, 7], ⟨378, true, (284039/1000000)⟩⟩, ⟨.polynomial 1, [21, 59, 56], ⟨145, true, (350391/1000000)⟩⟩, ⟨.polynomial 48, [60, 21, 52], ⟨149, true, (76849/250000)⟩⟩, ⟨.polynomial 49, [58, 21, 27], ⟨156, true, (174891/500000)⟩⟩, ⟨.polynomial 50, [59, 21, 55], ⟨158, true, (357369/1000000)⟩⟩, ⟨.polynomial 51, [56, 55, 21], ⟨189, true, (306123/1000000)⟩⟩]
def state9 : List Endpoint := [⟨189, true, (306123/1000000)⟩, ⟨158, true, (357369/1000000)⟩, ⟨156, true, (174891/500000)⟩, ⟨149, true, (76849/250000)⟩, ⟨145, true, (350391/1000000)⟩, ⟨378, true, (284039/1000000)⟩, ⟨135, true, (267933/500000)⟩, ⟨349, true, (340979/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [80, 34, 33, 7, 32], ⟨39, true, (314351/1000000)⟩⟩, ⟨.polynomial 53, [81, 28, 19, 72, 18], ⟨36, true, (52901/500000)⟩⟩, ⟨.polynomial 54, [75, 37, 72, 8, 34], ⟨358, true, (7833/62500)⟩⟩, ⟨.polynomial 4, [75, 69, 73, 7, 49], ⟨148, true, (153631/1000000)⟩⟩, ⟨.polynomial 55, [83, 5, 15, 1, 49], ⟨58, true, (8099/31250)⟩⟩, ⟨.polynomial 56, [38, 8, 15, 77, 47], ⟨14, true, (30869/100000)⟩⟩, ⟨.polynomial 57, [39, 6, 16, 41, 48], ⟨18, true, (253563/1000000)⟩⟩, ⟨.polynomial 9, [79, 68, 13, 71, 48], ⟨137, true, (19511/125000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (19511/125000)⟩, ⟨18, true, (253563/1000000)⟩, ⟨14, true, (30869/100000)⟩, ⟨58, true, (8099/31250)⟩, ⟨148, true, (153631/1000000)⟩, ⟨358, true, (7833/62500)⟩, ⟨36, true, (52901/500000)⟩, ⟨39, true, (314351/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [26, 67, 84, 37, 23], ⟨57, true, (142069/1000000)⟩⟩, ⟨.polynomial 59, [27, 65, 85, 1, 24], ⟨17, true, (111577/1000000)⟩⟩, ⟨.polynomial 59, [28, 66, 86, 2, 48], ⟨379, true, (181143/1000000)⟩⟩, ⟨.polynomial 60, [19, 72, 40, 75, 39], ⟨457, true, (171791/1000000)⟩⟩, ⟨.polynomial 61, [90, 78, 7, 82, 56], ⟨48, true, (53207/500000)⟩⟩, ⟨.polynomial 62, [20, 72, 2, 78, 27], ⟨359, true, (65829/500000)⟩⟩, ⟨.polynomial 63, [86, 90, 17, 32, 21, 4, 56], ⟨47, true, (257779/1000000)⟩⟩, ⟨.polynomial 64, [36, 85, 92, 87, 8, 86, 70], ⟨168, true, (53151/500000)⟩⟩]
def state11 : List Endpoint := [⟨168, true, (53151/500000)⟩, ⟨47, true, (257779/1000000)⟩, ⟨359, true, (65829/500000)⟩, ⟨48, true, (53207/500000)⟩, ⟨457, true, (171791/1000000)⟩, ⟨379, true, (181143/1000000)⟩, ⟨17, true, (111577/1000000)⟩, ⟨57, true, (142069/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [18, 86, 0, 89, 17, 87, 48], ⟨568, true, (11447/100000)⟩⟩, ⟨.polynomial 16, [91, 85, 20, 92, 26, 88, 64], ⟨136, true, (111513/1000000)⟩⟩, ⟨.polynomial 66, [81, 36, 95, 26, 5, 45, 38], ⟨46, true, (122113/1000000)⟩⟩, ⟨.polynomial 67, [98, 15, 16, 13, 97, 23, 51], ⟨58, true, (316043/1000000)⟩⟩, ⟨.polynomial 68, [98, 23, 87, 14, 19, 16, 52], ⟨89, true, (31947/100000)⟩⟩, ⟨.polynomial 19, [100, 24, 32, 28, 54, 86, 66], ⟨49, true, (334403/1000000)⟩⟩, ⟨.polynomial 69, [30, 82, 11, 26, 29, 83, 67], ⟨479, true, (17867/125000)⟩⟩, ⟨.polynomial 70, [28, 83, 90, 84, 12, 24, 68], ⟨789, true, (133597/1000000)⟩⟩]
def state12 : List Endpoint := [⟨789, true, (133597/1000000)⟩, ⟨479, true, (17867/125000)⟩, ⟨49, true, (334403/1000000)⟩, ⟨89, true, (31947/100000)⟩, ⟨58, true, (316043/1000000)⟩, ⟨46, true, (122113/1000000)⟩, ⟨136, true, (111513/1000000)⟩, ⟨568, true, (11447/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨789, true, (133597/1000000)⟩, ⟨479, true, (17867/125000)⟩, ⟨49, true, (334403/1000000)⟩, ⟨89, true, (31947/100000)⟩, ⟨58, true, (316043/1000000)⟩, ⟨46, true, (122113/1000000)⟩, ⟨136, true, (111513/1000000)⟩, ⟨568, true, (11447/100000)⟩, ⟨47, true, (257779/1000000)⟩, ⟨359, true, (65829/500000)⟩, ⟨457, true, (171791/1000000)⟩, ⟨17, true, (111577/1000000)⟩, ⟨57, true, (142069/1000000)⟩, ⟨137, true, (19511/125000)⟩, ⟨14, true, (30869/100000)⟩, ⟨148, true, (153631/1000000)⟩, ⟨36, true, (52901/500000)⟩, ⟨158, true, (357369/1000000)⟩, ⟨149, true, (76849/250000)⟩, ⟨145, true, (350391/1000000)⟩, ⟨135, true, (267933/500000)⟩, ⟨349, true, (340979/1000000)⟩, ⟨347, true, (32367/100000)⟩, ⟨15, true, (302179/1000000)⟩, ⟨579, false, (41649/200000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨37, true, (162903/500000)⟩, ⟨478, true, (6767/62500)⟩, ⟨137, false, (331013/1000000)⟩, ⟨357, true, (287783/1000000)⟩, ⟨134, false, (68921/100000)⟩, ⟨13, true, (292983/1000000)⟩, ⟨139, true, (206357/500000)⟩, ⟨457, false, (387433/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 20, 22, 25, 27, 28, 30, 31, 32, 35, 36, 38, 40, 41, 42, 43, 52, 53, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 100, 101, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [71, 56, 67, 11, 70, 59, 30], ⟨45, true, (67481/250000)⟩⟩, ⟨.polynomial 23, [21, 70, 24, 64, 34, 8, 51], ⟨168, true, (127183/1000000)⟩⟩, ⟨.polynomial 24, [69, 0, 21, 65, 22, 60, 34], ⟨568, true, (7119/50000)⟩⟩, ⟨.polynomial 72, [21, 66, 37, 61, 24, 1, 35], ⟨689, true, (160091/1000000)⟩⟩, ⟨.polynomial 25, [74, 55, 24, 72, 37, 58, 50], ⟨379, true, (19143/100000)⟩⟩, ⟨.polynomial 73, [21, 10, 70], ⟨34, true, (64183/200000)⟩⟩, ⟨.polynomial 74, [22, 75, 69], ⟨38, true, (145901/500000)⟩⟩, ⟨.polynomial 28, [19, 18, 63], ⟨15, true, (173323/500000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (173323/500000)⟩, ⟨38, true, (145901/500000)⟩, ⟨34, true, (64183/200000)⟩, ⟨379, true, (19143/100000)⟩, ⟨689, true, (160091/1000000)⟩, ⟨568, true, (7119/50000)⟩, ⟨168, true, (127183/1000000)⟩, ⟨45, true, (67481/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [19, 76, 59], ⟨19, true, (297577/1000000)⟩⟩, ⟨.polynomial 76, [36, 4, 34], ⟨349, false, (359659/500000)⟩⟩, ⟨.polynomial 77, [41, 23, 66], ⟨135, true, (536871/1000000)⟩⟩, ⟨.polynomial 78, [37, 6, 35], ⟨359, false, (588977/1000000)⟩⟩, ⟨.polynomial 31, [18, 75, 10], ⟨138, true, (20731/62500)⟩⟩, ⟨.polynomial 32, [26, 8, 64], ⟨139, true, (220259/500000)⟩⟩, ⟨.polynomial 79, [77, 76, 10], ⟨389, true, (346091/1000000)⟩⟩, ⟨.polynomial 33, [25, 74, 71], ⟨145, true, (357791/1000000)⟩⟩]
def state14 : List Endpoint := [⟨145, true, (357791/1000000)⟩, ⟨389, true, (346091/1000000)⟩, ⟨139, true, (220259/500000)⟩, ⟨138, true, (20731/62500)⟩, ⟨359, false, (588977/1000000)⟩, ⟨135, true, (536871/1000000)⟩, ⟨349, false, (359659/500000)⟩, ⟨19, true, (297577/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [75, 17, 67], ⟨149, true, (41117/125000)⟩⟩, ⟨.polynomial 36, [69, 68, 17], ⟨189, true, (319597/1000000)⟩⟩, ⟨.polynomial 80, [3, 6], ⟨358, true, (73417/500000)⟩⟩, ⟨.polynomial 38, [11], ⟨13, true, (173323/500000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (642209/1000000)⟩⟩, ⟨.polynomial 81, [10], ⟨345, false, (463129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 85, 91, 38, 36, 88, 37], ⟨146, true, (112191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 86, 92, 39, 31, 45, 52], ⟨467, true, (84297/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (84297/500000)⟩, ⟨146, true, (112191/500000)⟩, ⟨345, false, (463129/1000000)⟩, ⟨134, false, (642209/1000000)⟩, ⟨13, true, (173323/500000)⟩, ⟨358, true, (73417/500000)⟩, ⟨189, true, (319597/1000000)⟩, ⟨149, true, (41117/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 87, 93, 40, 26, 45, 81], ⟨469, true, (173899/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [70, 76, 93, 36, 95, 14, 34], ⟨357, true, (304013/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [71, 77, 94, 37, 6, 66], ⟨137, false, (159749/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [72, 78, 95, 38, 43, 33, 89], ⟨367, true, (99719/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [73, 79, 96, 39, 21, 15, 13], ⟨378, true, (157169/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [74, 80, 97, 40, 28, 13, 89], ⟨457, true, (93891/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [75, 81, 98, 41, 34, 47, 83], ⟨578, true, (49397/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [76, 82, 99, 42, 34, 13], ⟨789, true, (13713/100000)⟩⟩]
def state16 : List Endpoint := [⟨789, true, (13713/100000)⟩, ⟨578, true, (49397/250000)⟩, ⟨457, true, (93891/500000)⟩, ⟨378, true, (157169/500000)⟩, ⟨367, true, (99719/1000000)⟩, ⟨137, false, (159749/500000)⟩, ⟨357, true, (304013/1000000)⟩, ⟨469, true, (173899/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨789, true, (13713/100000)⟩, ⟨578, true, (49397/250000)⟩, ⟨457, true, (93891/500000)⟩, ⟨378, true, (157169/500000)⟩, ⟨367, true, (99719/1000000)⟩, ⟨137, false, (159749/500000)⟩, ⟨357, true, (304013/1000000)⟩, ⟨469, true, (173899/1000000)⟩, ⟨467, true, (84297/500000)⟩, ⟨146, true, (112191/500000)⟩, ⟨345, false, (463129/1000000)⟩, ⟨134, false, (642209/1000000)⟩, ⟨13, true, (173323/500000)⟩, ⟨358, true, (73417/500000)⟩, ⟨149, true, (41117/125000)⟩, ⟨389, true, (346091/1000000)⟩, ⟨139, true, (220259/500000)⟩, ⟨135, true, (536871/1000000)⟩, ⟨349, false, (359659/500000)⟩, ⟨19, true, (297577/1000000)⟩, ⟨34, true, (64183/200000)⟩, ⟨379, true, (19143/100000)⟩, ⟨568, true, (7119/50000)⟩, ⟨168, true, (127183/1000000)⟩, ⟨46, true, (122113/1000000)⟩, ⟨359, true, (65829/500000)⟩, ⟨57, true, (142069/1000000)⟩, ⟨137, true, (19511/125000)⟩, ⟨14, true, (30869/100000)⟩, ⟨148, true, (153631/1000000)⟩, ⟨349, true, (340979/1000000)⟩, ⟨579, false, (41649/200000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨347, false, (108387/200000)⟩, ⟨37, true, (162903/500000)⟩, ⟨457, false, (387433/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 21, 22, 23, 26, 27, 29, 30, 37, 41, 44, 45, 46, 47, 53, 56, 57, 58, 59, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [34, 8, 4, 65, 20, 35], ⟨36, true, (1437/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [19, 8, 63, 66, 13, 29, 20], ⟨16, true, (77719/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [20, 9, 64, 67, 68, 18], ⟨136, true, (14013/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [47, 60, 30, 9, 46, 45], ⟨378, false, (577669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 61, 31, 10, 68, 65, 33], ⟨478, true, (114029/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [46, 57, 26, 32, 17, 24], ⟨17, true, (57019/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 63, 65, 8, 26, 75, 18], ⟨37, true, (363197/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 64, 66, 9, 17, 18], ⟨347, false, (127253/250000)⟩⟩]
def state17 : List Endpoint := [⟨347, false, (127253/250000)⟩, ⟨37, true, (363197/1000000)⟩, ⟨17, true, (57019/500000)⟩, ⟨478, true, (114029/1000000)⟩, ⟨378, false, (577669/1000000)⟩, ⟨136, true, (14013/125000)⟩, ⟨16, true, (77719/250000)⟩, ⟨36, true, (1437/12500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [48, 65, 67, 10, 74, 25], ⟨137, true, (156251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [49, 66, 68, 11, 39, 34, 50], ⟨379, false, (194769/500000)⟩⟩, ⟨.polynomial 82, [9, 34, 75], ⟨34, true, (330073/1000000)⟩⟩, ⟨.polynomial 83, [10, 79, 74], ⟨38, true, (1881/6250)⟩⟩, ⟨.polynomial 42, [38, 6, 69], ⟨15, true, (349107/1000000)⟩⟩, ⟨.polynomial 0, [7, 80, 65], ⟨19, true, (150019/500000)⟩⟩, ⟨.polynomial 84, [79, 11, 23], ⟨134, true, (214743/500000)⟩⟩, ⟨.polynomial 44, [80, 19, 23], ⟨347, true, (361313/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (361313/1000000)⟩, ⟨134, true, (214743/500000)⟩, ⟨19, true, (150019/500000)⟩, ⟨15, true, (349107/1000000)⟩, ⟨38, true, (1881/6250)⟩, ⟨34, true, (330073/1000000)⟩, ⟨379, false, (194769/500000)⟩, ⟨137, true, (156251/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [81, 78, 23], ⟨349, true, (359899/1000000)⟩⟩, ⟨.polynomial 46, [23, 8, 74], ⟨135, true, (34579/62500)⟩⟩, ⟨.polynomial 85, [15, 81, 41], ⟨138, true, (332287/1000000)⟩⟩, ⟨.polynomial 86, [10, 40, 71], ⟨139, true, (440681/1000000)⟩⟩, ⟨.polynomial 1, [22, 79, 77], ⟨145, true, (186891/500000)⟩⟩, ⟨.polynomial 50, [78, 22, 74], ⟨158, true, (95897/250000)⟩⟩, ⟨.polynomial 51, [75, 74, 22], ⟨189, true, (32313/100000)⟩⟩, ⟨.polynomial 52, [12, 3, 35, 6, 34], ⟨39, true, (420757/1000000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (420757/1000000)⟩, ⟨189, true, (32313/100000)⟩, ⟨158, true, (95897/250000)⟩, ⟨145, true, (186891/500000)⟩, ⟨139, true, (440681/1000000)⟩, ⟨138, true, (332287/1000000)⟩, ⟨135, true, (34579/62500)⟩, ⟨349, true, (359899/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [13, 28, 17, 89, 16], ⟨36, true, (65511/500000)⟩⟩, ⟨.polynomial 87, [14, 54, 53, 89, 36], ⟨48, true, (123663/1000000)⟩⟩, ⟨.polynomial 4, [11, 87, 90, 5, 36], ⟨148, true, (80651/500000)⟩⟩, ⟨.polynomial 88, [9, 88, 40, 6, 65], ⟨345, true, (63509/500000)⟩⟩, ⟨.polynomial 56, [40, 42, 14, 13, 69], ⟨14, true, (352009/1000000)⟩⟩, ⟨.polynomial 57, [41, 6, 15, 10, 70], ⟨18, true, (153413/500000)⟩⟩, ⟨.polynomial 9, [15, 87, 12, 89, 70], ⟨137, true, (159383/1000000)⟩⟩, ⟨.polynomial 58, [24, 86, 98, 37, 21], ⟨57, true, (39823/250000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (39823/250000)⟩, ⟨137, true, (159383/1000000)⟩, ⟨18, true, (153413/500000)⟩, ⟨14, true, (352009/1000000)⟩, ⟨345, true, (63509/500000)⟩, ⟨148, true, (80651/500000)⟩, ⟨48, true, (123663/1000000)⟩, ⟨36, true, (65511/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [25, 84, 99, 1, 22], ⟨17, true, (124763/1000000)⟩⟩, ⟨.polynomial 59, [26, 85, 100, 2, 70], ⟨379, true, (196437/1000000)⟩⟩, ⟨.polynomial 60, [18, 91, 40, 93, 70], ⟨137, true, (31941/200000)⟩⟩, ⟨.polynomial 60, [19, 92, 41, 94, 40], ⟨457, true, (3026/15625)⟩⟩, ⟨.polynomial 89, [1, 31, 39, 95, 28], ⟨178, true, (11651/125000)⟩⟩, ⟨.polynomial 90, [21, 89, 3, 96, 42], ⟨479, true, (3247/20000)⟩⟩, ⟨.polynomial 91, [14, 93, 105, 63, 28], ⟨59, true, (26377/200000)⟩⟩, ⟨.polynomial 62, [22, 94, 5, 99, 71], ⟨359, true, (28057/200000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (28057/200000)⟩, ⟨59, true, (26377/200000)⟩, ⟨479, true, (3247/20000)⟩, ⟨178, true, (11651/125000)⟩, ⟨457, true, (3026/15625)⟩, ⟨137, true, (31941/200000)⟩, ⟨379, true, (196437/1000000)⟩, ⟨17, true, (124763/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨359, true, (28057/200000)⟩, ⟨59, true, (26377/200000)⟩, ⟨479, true, (3247/20000)⟩, ⟨178, true, (11651/125000)⟩, ⟨457, true, (3026/15625)⟩, ⟨137, true, (31941/200000)⟩, ⟨17, true, (124763/1000000)⟩, ⟨57, true, (39823/250000)⟩, ⟨18, true, (153413/500000)⟩, ⟨14, true, (352009/1000000)⟩, ⟨345, true, (63509/500000)⟩, ⟨148, true, (80651/500000)⟩, ⟨48, true, (123663/1000000)⟩, ⟨36, true, (65511/500000)⟩, ⟨39, true, (420757/1000000)⟩, ⟨158, true, (95897/250000)⟩, ⟨145, true, (186891/500000)⟩, ⟨139, true, (440681/1000000)⟩, ⟨135, true, (34579/62500)⟩, ⟨349, true, (359899/1000000)⟩, ⟨347, true, (361313/1000000)⟩, ⟨134, true, (214743/500000)⟩, ⟨19, true, (150019/500000)⟩, ⟨15, true, (349107/1000000)⟩, ⟨38, true, (1881/6250)⟩, ⟨34, true, (330073/1000000)⟩, ⟨347, false, (127253/250000)⟩, ⟨37, true, (363197/1000000)⟩, ⟨478, true, (114029/1000000)⟩, ⟨378, false, (577669/1000000)⟩, ⟨16, true, (77719/250000)⟩, ⟨378, true, (157169/500000)⟩, ⟨367, true, (99719/1000000)⟩, ⟨137, false, (159749/500000)⟩, ⟨357, true, (304013/1000000)⟩, ⟨146, true, (112191/500000)⟩, ⟨134, false, (642209/1000000)⟩, ⟨13, true, (173323/500000)⟩, ⟨358, true, (73417/500000)⟩, ⟨149, true, (41117/125000)⟩, ⟨389, true, (346091/1000000)⟩, ⟨568, true, (7119/50000)⟩, ⟨579, false, (41649/200000)⟩, ⟨479, false, (368813/1000000)⟩, ⟨357, false, (286081/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 36, 38, 43, 44, 45, 46, 49, 51, 52, 53, 54, 55, 62, 71, 72, 73, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 92, [21, 72, 11, 13, 69, 30, 49], ⟨46, true, (130417/1000000)⟩⟩, ⟨.polynomial 93, [40, 14, 18, 0, 20, 31, 37], ⟨69, true, (330817/1000000)⟩⟩, ⟨.polynomial 63, [23, 73, 41, 29, 21, 8, 50], ⟨47, true, (59221/200000)⟩⟩, ⟨.polynomial 94, [42, 27, 20, 15, 22, 11, 39], ⟨89, true, (205477/500000)⟩⟩, ⟨.polynomial 95, [66, 0, 7, 5, 19, 75, 56], ⟨578, true, (39771/200000)⟩⟩, ⟨.polynomial 96, [14, 72, 44, 18, 27, 75, 59], ⟨136, true, (30899/250000)⟩⟩, ⟨.polynomial 66, [69, 33, 78, 26, 18, 38, 35], ⟨46, true, (137987/1000000)⟩⟩, ⟨.polynomial 67, [80, 18, 45, 16, 31, 23, 43], ⟨58, true, (77737/200000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (77737/200000)⟩, ⟨46, true, (137987/1000000)⟩, ⟨136, true, (30899/250000)⟩, ⟨578, true, (39771/200000)⟩, ⟨89, true, (205477/500000)⟩, ⟨47, true, (59221/200000)⟩, ⟨69, true, (330817/1000000)⟩, ⟨46, true, (130417/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 97, [35, 19, 39, 17, 32, 72, 44], ⟨78, true, (307101/1000000)⟩⟩, ⟨.polynomial 68, [33, 48, 49, 18, 23, 20, 45], ⟨89, true, (44953/100000)⟩⟩, ⟨.polynomial 98, [1, 71, 0, 72, 81, 25, 63], ⟨789, true, (160669/1000000)⟩⟩, ⟨.polynomial 71, [36, 73, 21, 17, 84, 75, 44], ⟨45, true, (59971/200000)⟩⟩, ⟨.polynomial 23, [30, 84, 35, 80, 49, 53, 69], ⟨168, true, (30411/200000)⟩⟩, ⟨.polynomial 72, [52, 81, 30, 76, 32, 0, 49], ⟨689, true, (196663/1000000)⟩⟩, ⟨.polynomial 25, [87, 72, 32, 85, 51, 74, 67], ⟨379, true, (50361/250000)⟩⟩, ⟨.polynomial 73, [28, 8, 85], ⟨34, true, (362009/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (362009/1000000)⟩, ⟨379, true, (50361/250000)⟩, ⟨689, true, (196663/1000000)⟩, ⟨168, true, (30411/200000)⟩, ⟨45, true, (59971/200000)⟩, ⟨789, true, (160669/1000000)⟩, ⟨89, true, (44953/100000)⟩, ⟨78, true, (307101/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [29, 88, 84], ⟨38, true, (158511/500000)⟩⟩, ⟨.polynomial 28, [24, 23, 79], ⟨15, true, (75411/200000)⟩⟩, ⟨.polynomial 75, [24, 89, 76], ⟨19, true, (310763/1000000)⟩⟩, ⟨.polynomial 99, [89, 13, 54], ⟨134, true, (220489/500000)⟩⟩, ⟨.polynomial 76, [46, 5, 63], ⟨349, false, (676381/1000000)⟩⟩, ⟨.polynomial 77, [55, 26, 83], ⟨135, true, (278359/500000)⟩⟩, ⟨.polynomial 78, [66, 7, 64], ⟨359, false, (578963/1000000)⟩⟩, ⟨.polynomial 31, [17, 91, 10], ⟨138, true, (368651/1000000)⟩⟩]
def state24 : List Endpoint := [⟨138, true, (368651/1000000)⟩, ⟨359, false, (578963/1000000)⟩, ⟨135, true, (278359/500000)⟩, ⟨349, false, (676381/1000000)⟩, ⟨134, true, (220489/500000)⟩, ⟨19, true, (310763/1000000)⟩, ⟨15, true, (75411/200000)⟩, ⟨38, true, (158511/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨138, true, (368651/1000000)⟩, ⟨359, false, (578963/1000000)⟩, ⟨135, true, (278359/500000)⟩, ⟨349, false, (676381/1000000)⟩, ⟨134, true, (220489/500000)⟩, ⟨19, true, (310763/1000000)⟩, ⟨15, true, (75411/200000)⟩, ⟨38, true, (158511/500000)⟩, ⟨34, true, (362009/1000000)⟩, ⟨379, true, (50361/250000)⟩, ⟨689, true, (196663/1000000)⟩, ⟨168, true, (30411/200000)⟩, ⟨45, true, (59971/200000)⟩, ⟨789, true, (160669/1000000)⟩, ⟨89, true, (44953/100000)⟩, ⟨58, true, (77737/200000)⟩, ⟨46, true, (137987/1000000)⟩, ⟨136, true, (30899/250000)⟩, ⟨578, true, (39771/200000)⟩, ⟨47, true, (59221/200000)⟩, ⟨69, true, (330817/1000000)⟩, ⟨359, true, (28057/200000)⟩, ⟨479, true, (3247/20000)⟩, ⟨178, true, (11651/125000)⟩, ⟨457, true, (3026/15625)⟩, ⟨137, true, (31941/200000)⟩, ⟨17, true, (124763/1000000)⟩, ⟨14, true, (352009/1000000)⟩, ⟨345, true, (63509/500000)⟩, ⟨148, true, (80651/500000)⟩, ⟨36, true, (65511/500000)⟩, ⟨349, true, (359899/1000000)⟩, ⟨347, true, (361313/1000000)⟩, ⟨347, false, (127253/250000)⟩, ⟨37, true, (363197/1000000)⟩, ⟨478, true, (114029/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 33, 34, 35, 37, 43, 44, 50, 51, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [25, 9, 49], ⟨139, true, (454149/1000000)⟩⟩, ⟨.polynomial 79, [60, 59, 11], ⟨389, true, (382663/1000000)⟩⟩, ⟨.polynomial 33, [26, 57, 55], ⟨145, true, (23729/62500)⟩⟩, ⟨.polynomial 34, [58, 25, 52], ⟨149, true, (6967/20000)⟩⟩, ⟨.polynomial 35, [57, 22, 27], ⟨158, true, (385063/1000000)⟩⟩, ⟨.polynomial 36, [28, 54, 18], ⟨189, true, (346877/1000000)⟩⟩, ⟨.polynomial 80, [4, 7], ⟨358, true, (10381/62500)⟩⟩, ⟨.polynomial 38, [13], ⟨13, true, (75411/200000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (75411/200000)⟩, ⟨358, true, (10381/62500)⟩, ⟨189, true, (346877/1000000)⟩, ⟨158, true, (385063/1000000)⟩, ⟨149, true, (6967/20000)⟩, ⟨145, true, (23729/62500)⟩, ⟨389, true, (382663/1000000)⟩, ⟨139, true, (454149/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [5], ⟨134, false, (38771/62500)⟩⟩, ⟨.polynomial 39, [13], ⟨145, false, (279511/500000)⟩⟩, ⟨.polynomial 81, [38], ⟨135, false, (436491/500000)⟩⟩, ⟨.polynomial 81, [13], ⟨345, false, (221641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 71, 75, 42, 39, 16, 41], ⟨146, true, (11953/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 72, 76, 43, 32, 45, 48], ⟨467, true, (92503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 73, 77, 44, 40, 39, 37], ⟨167, true, (13677/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [62, 74, 78, 45, 20, 14, 9], ⟨169, true, (85719/250000)⟩⟩]
def state26 : List Endpoint := [⟨169, true, (85719/250000)⟩, ⟨167, true, (13677/125000)⟩, ⟨467, true, (92503/500000)⟩, ⟨146, true, (11953/50000)⟩, ⟨345, false, (221641/500000)⟩, ⟨135, false, (436491/500000)⟩, ⟨145, false, (279511/500000)⟩, ⟨134, false, (38771/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [59, 65, 78, 42, 80, 18, 37], ⟨357, true, (313197/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [60, 66, 79, 43, 9, 56], ⟨137, false, (312973/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [61, 67, 80, 44, 48, 35, 76], ⟨367, true, (26931/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [62, 68, 81, 45, 26, 19, 17], ⟨378, true, (86749/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [63, 69, 82, 46, 32, 17, 76], ⟨457, true, (99449/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [64, 70, 83, 47, 36, 16, 71], ⟨578, true, (109559/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [65, 71, 84, 48, 42, 6], ⟨679, true, (1807/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [66, 72, 85, 49, 37, 17], ⟨789, true, (42723/250000)⟩⟩]
def state27 : List Endpoint := [⟨789, true, (42723/250000)⟩, ⟨679, true, (1807/12500)⟩, ⟨578, true, (109559/500000)⟩, ⟨457, true, (99449/500000)⟩, ⟨378, true, (86749/250000)⟩, ⟨367, true, (26931/250000)⟩, ⟨137, false, (312973/1000000)⟩, ⟨357, true, (313197/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [15, 11, 41, 85, 55, 20], ⟨469, true, (190919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [58, 11, 6, 86, 33, 59], ⟨36, true, (142971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [59, 12, 7, 87, 17, 81], ⟨146, false, (358721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [30, 2, 85, 88, 19, 54, 32], ⟨16, true, (167573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [17, 81, 53, 11, 69, 68], ⟨378, false, (576307/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 82, 84, 8, 37, 93, 21], ⟨37, true, (197627/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 83, 85, 9, 18, 21], ⟨347, false, (487681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [21, 84, 86, 10, 35, 33], ⟨137, true, (82989/500000)⟩⟩]
def state28 : List Endpoint := [⟨137, true, (82989/500000)⟩, ⟨347, false, (487681/1000000)⟩, ⟨37, true, (197627/500000)⟩, ⟨378, false, (576307/1000000)⟩, ⟨16, true, (167573/500000)⟩, ⟨146, false, (358721/1000000)⟩, ⟨36, true, (142971/1000000)⟩, ⟨469, true, (190919/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨137, true, (82989/500000)⟩, ⟨347, false, (487681/1000000)⟩, ⟨37, true, (197627/500000)⟩, ⟨378, false, (576307/1000000)⟩, ⟨16, true, (167573/500000)⟩, ⟨146, false, (358721/1000000)⟩, ⟨36, true, (142971/1000000)⟩, ⟨469, true, (190919/1000000)⟩, ⟨789, true, (42723/250000)⟩, ⟨679, true, (1807/12500)⟩, ⟨578, true, (109559/500000)⟩, ⟨457, true, (99449/500000)⟩, ⟨378, true, (86749/250000)⟩, ⟨367, true, (26931/250000)⟩, ⟨137, false, (312973/1000000)⟩, ⟨357, true, (313197/1000000)⟩, ⟨167, true, (13677/125000)⟩, ⟨467, true, (92503/500000)⟩, ⟨146, true, (11953/50000)⟩, ⟨345, false, (221641/500000)⟩, ⟨145, false, (279511/500000)⟩, ⟨134, false, (38771/62500)⟩, ⟨13, true, (75411/200000)⟩, ⟨358, true, (10381/62500)⟩, ⟨149, true, (6967/20000)⟩, ⟨389, true, (382663/1000000)⟩, ⟨138, true, (368651/1000000)⟩, ⟨19, true, (310763/1000000)⟩, ⟨379, true, (50361/250000)⟩, ⟨168, true, (30411/200000)⟩, ⟨46, true, (137987/1000000)⟩, ⟨136, true, (30899/250000)⟩, ⟨359, true, (28057/200000)⟩, ⟨178, true, (11651/125000)⟩, ⟨14, true, (352009/1000000)⟩, ⟨148, true, (80651/500000)⟩, ⟨349, true, (359899/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨158, false, (52743206361/63001000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 28, 30, 32, 37, 41, 43, 48, 49, 53, 55, 59, 61, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [20, 53, 55, 11, 36, 32, 40], ⟨379, false, (377209/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [21, 54, 56, 12, 21], ⟨457, false, (186511/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [22, 55, 57, 13, 58, 41], ⟨479, false, (363673/1000000)⟩⟩, ⟨.polynomial 82, [9, 33, 64], ⟨34, true, (186979/500000)⟩⟩, ⟨.polynomial 83, [10, 67, 63], ⟨38, true, (328971/1000000)⟩⟩, ⟨.polynomial 84, [66, 36, 23], ⟨134, true, (56957/125000)⟩⟩, ⟨.polynomial 44, [67, 19, 23], ⟨347, true, (38573/100000)⟩⟩, ⟨.polynomial 45, [68, 65, 14], ⟨349, true, (376919/1000000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (376919/1000000)⟩, ⟨347, true, (38573/100000)⟩, ⟨134, true, (56957/125000)⟩, ⟨38, true, (328971/1000000)⟩, ⟨34, true, (186979/500000)⟩, ⟨479, false, (363673/1000000)⟩, ⟨457, false, (186511/500000)⟩, ⟨379, false, (377209/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [23, 8, 61], ⟨135, true, (22887/40000)⟩⟩, ⟨.polynomial 86, [9, 37, 59], ⟨139, true, (230211/500000)⟩⟩, ⟨.polynomial 1, [21, 65, 63], ⟨145, true, (192449/500000)⟩⟩, ⟨.polynomial 50, [64, 21, 44], ⟨158, true, (202663/500000)⟩⟩, ⟨.polynomial 100, [28, 62, 21], ⟨169, true, (10843/31250)⟩⟩, ⟨.polynomial 51, [46, 63, 21], ⟨189, true, (3571/10000)⟩⟩, ⟨.polynomial 52, [10, 4, 36, 6, 35], ⟨39, true, (506657/1000000)⟩⟩, ⟨.polynomial 53, [11, 28, 17, 76, 16], ⟨36, true, (78989/500000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (78989/500000)⟩, ⟨39, true, (506657/1000000)⟩, ⟨189, true, (3571/10000)⟩, ⟨169, true, (10843/31250)⟩, ⟨158, true, (202663/500000)⟩, ⟨145, true, (192449/500000)⟩, ⟨139, true, (230211/500000)⟩, ⟨135, true, (22887/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 101, [50, 70, 46, 51, 21], ⟨48, true, (76653/500000)⟩⟩, ⟨.polynomial 4, [11, 74, 77, 6, 36], ⟨148, true, (176347/1000000)⟩⟩, ⟨.polynomial 102, [11, 75, 78, 29, 37], ⟨478, true, (61327/500000)⟩⟩, ⟨.polynomial 103, [79, 75, 11, 76, 38], ⟨489, true, (24647/250000)⟩⟩, ⟨.polynomial 104, [81, 44, 12, 38, 41], ⟨469, true, (98739/500000)⟩⟩, ⟨.polynomial 88, [12, 78, 44, 10, 59], ⟨345, true, (34981/250000)⟩⟩, ⟨.polynomial 56, [44, 46, 49, 16, 62], ⟨14, true, (395577/1000000)⟩⟩, ⟨.polynomial 57, [45, 9, 50, 49, 63], ⟨18, true, (361173/1000000)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (361173/1000000)⟩, ⟨14, true, (395577/1000000)⟩, ⟨345, true, (34981/250000)⟩, ⟨469, true, (98739/500000)⟩, ⟨489, true, (24647/250000)⟩, ⟨478, true, (61327/500000)⟩, ⟨148, true, (176347/1000000)⟩, ⟨48, true, (76653/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 9, [18, 77, 15, 79, 44], ⟨137, true, (170991/1000000)⟩⟩, ⟨.polynomial 58, [27, 76, 87, 40, 24], ⟨57, true, (87333/500000)⟩⟩, ⟨.polynomial 59, [28, 76, 88, 1, 25], ⟨17, true, (69803/500000)⟩⟩, ⟨.polynomial 59, [29, 77, 89, 2, 64], ⟨379, true, (4257/20000)⟩⟩, ⟨.polynomial 60, [21, 81, 43, 83, 26], ⟨137, true, (174253/1000000)⟩⟩, ⟨.polynomial 89, [0, 10, 41, 84, 30], ⟨178, true, (109997/1000000)⟩⟩, ⟨.polynomial 90, [23, 80, 2, 85, 44], ⟨479, true, (44467/250000)⟩⟩, ⟨.polynomial 10, [16, 55, 58, 23, 71], ⟨49, true, (85109/200000)⟩⟩]
def state32 : List Endpoint := [⟨49, true, (85109/200000)⟩, ⟨479, true, (44467/250000)⟩, ⟨178, true, (109997/1000000)⟩, ⟨137, true, (174253/1000000)⟩, ⟨379, true, (4257/20000)⟩, ⟨17, true, (69803/500000)⟩, ⟨57, true, (87333/500000)⟩, ⟨137, true, (170991/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 91, [17, 83, 94, 64, 31], ⟨59, true, (79751/500000)⟩⟩, ⟨.polynomial 62, [25, 84, 5, 89, 30], ⟨359, true, (75409/500000)⟩⟩, ⟨.polynomial 92, [28, 97, 16, 18, 94, 38, 75], ⟨46, true, (146961/1000000)⟩⟩, ⟨.polynomial 93, [59, 19, 25, 0, 27, 39, 56], ⟨69, true, (16057/40000)⟩⟩, ⟨.polynomial 94, [60, 31, 26, 19, 28, 12, 57], ⟨89, true, (51797/100000)⟩⟩, ⟨.polynomial 14, [26, 99, 90, 5, 92, 4, 81], ⟨457, true, (20813/100000)⟩⟩, ⟨.polynomial 95, [91, 1, 8, 5, 26, 100, 82], ⟨578, true, (238601/1000000)⟩⟩, ⟨.polynomial 105, [68, 31, 25, 100, 26, 99, 60], ⟨689, true, (197943/1000000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (197943/1000000)⟩, ⟨578, true, (238601/1000000)⟩, ⟨457, true, (20813/100000)⟩, ⟨89, true, (51797/100000)⟩, ⟨69, true, (16057/40000)⟩, ⟨46, true, (146961/1000000)⟩, ⟨359, true, (75409/500000)⟩, ⟨59, true, (79751/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨689, true, (197943/1000000)⟩, ⟨578, true, (238601/1000000)⟩, ⟨457, true, (20813/100000)⟩, ⟨69, true, (16057/40000)⟩, ⟨359, true, (75409/500000)⟩, ⟨479, true, (44467/250000)⟩, ⟨178, true, (109997/1000000)⟩, ⟨137, true, (174253/1000000)⟩, ⟨379, true, (4257/20000)⟩, ⟨17, true, (69803/500000)⟩, ⟨57, true, (87333/500000)⟩, ⟨14, true, (395577/1000000)⟩, ⟨345, true, (34981/250000)⟩, ⟨469, true, (98739/500000)⟩, ⟨489, true, (24647/250000)⟩, ⟨478, true, (61327/500000)⟩, ⟨148, true, (176347/1000000)⟩, ⟨48, true, (76653/500000)⟩, ⟨36, true, (78989/500000)⟩, ⟨39, true, (506657/1000000)⟩, ⟨145, true, (192449/500000)⟩, ⟨139, true, (230211/500000)⟩, ⟨349, true, (376919/1000000)⟩, ⟨347, true, (38573/100000)⟩, ⟨38, true, (328971/1000000)⟩, ⟨34, true, (186979/500000)⟩, ⟨479, false, (363673/1000000)⟩, ⟨347, false, (487681/1000000)⟩, ⟨37, true, (197627/500000)⟩, ⟨378, false, (576307/1000000)⟩, ⟨378, true, (86749/250000)⟩, ⟨367, true, (26931/250000)⟩, ⟨137, false, (312973/1000000)⟩, ⟨357, true, (313197/1000000)⟩, ⟨146, true, (11953/50000)⟩, ⟨134, false, (38771/62500)⟩, ⟨13, true, (75411/200000)⟩, ⟨149, true, (6967/20000)⟩, ⟨389, true, (382663/1000000)⟩, ⟨19, true, (310763/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 4, 6, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 33, 35, 36, 37, 41, 42, 43, 52, 53, 54, 55, 58, 61, 62, 64, 65, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 96, [11, 58, 37, 18, 39, 61, 46], ⟨136, true, (14383/100000)⟩⟩, ⟨.polynomial 66, [55, 29, 64, 24, 18, 32, 30], ⟨46, true, (30937/200000)⟩⟩, ⟨.polynomial 106, [22, 32, 18, 35, 59, 9, 29], ⟨158, true, (210173/500000)⟩⟩, ⟨.polynomial 97, [31, 19, 33, 14, 27, 58, 38], ⟨78, true, (382953/1000000)⟩⟩, ⟨.polynomial 68, [28, 41, 42, 15, 23, 20, 39], ⟨89, true, (572781/1000000)⟩⟩, ⟨.polynomial 18, [41, 10, 44, 28, 24, 60, 45], ⟨47, true, (339211/1000000)⟩⟩, ⟨.polynomial 98, [2, 58, 1, 59, 68, 3, 51], ⟨789, true, (38781/200000)⟩⟩, ⟨.polynomial 71, [32, 60, 19, 16, 71, 62, 39], ⟨45, true, (20683/62500)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (20683/62500)⟩, ⟨789, true, (38781/200000)⟩, ⟨47, true, (339211/1000000)⟩, ⟨89, true, (572781/1000000)⟩, ⟨78, true, (382953/1000000)⟩, ⟨158, true, (210173/500000)⟩, ⟨46, true, (30937/200000)⟩, ⟨136, true, (14383/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 107, [44, 8, 29, 71, 47, 67, 55], ⟨168, true, (43593/250000)⟩⟩, ⟨.polynomial 72, [46, 68, 30, 63, 31, 0, 44], ⟨689, true, (227199/1000000)⟩⟩, ⟨.polynomial 73, [28, 8, 71], ⟨34, true, (405663/1000000)⟩⟩, ⟨.polynomial 74, [29, 74, 70], ⟨38, true, (171989/500000)⟩⟩, ⟨.polynomial 28, [22, 21, 65], ⟨15, true, (50909/125000)⟩⟩, ⟨.polynomial 75, [22, 75, 63], ⟨19, true, (162803/500000)⟩⟩, ⟨.polynomial 99, [75, 13, 48], ⟨134, true, (47589/100000)⟩⟩, ⟨.polynomial 30, [76, 73, 28], ⟨349, true, (191739/500000)⟩⟩]
def state35 : List Endpoint := [⟨349, true, (191739/500000)⟩, ⟨134, true, (47589/100000)⟩, ⟨19, true, (162803/500000)⟩, ⟨15, true, (50909/125000)⟩, ⟨38, true, (171989/500000)⟩, ⟨34, true, (405663/1000000)⟩, ⟨689, true, (227199/1000000)⟩, ⟨168, true, (43593/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 76, [43, 24, 42], ⟨349, false, (79813/125000)⟩⟩, ⟨.polynomial 77, [50, 24, 70], ⟨135, true, (11609/20000)⟩⟩, ⟨.polynomial 31, [17, 77, 9], ⟨138, true, (205601/500000)⟩⟩, ⟨.polynomial 32, [26, 27, 69], ⟨139, true, (480103/1000000)⟩⟩, ⟨.polynomial 79, [79, 78, 10], ⟨389, true, (413199/1000000)⟩⟩, ⟨.polynomial 33, [23, 76, 74], ⟨145, true, (39413/100000)⟩⟩, ⟨.polynomial 34, [77, 27, 72], ⟨149, true, (90967/250000)⟩⟩, ⟨.polynomial 35, [76, 24, 29], ⟨158, true, (220799/500000)⟩⟩]
def state36 : List Endpoint := [⟨158, true, (220799/500000)⟩, ⟨149, true, (90967/250000)⟩, ⟨145, true, (39413/100000)⟩, ⟨389, true, (413199/1000000)⟩, ⟨139, true, (480103/1000000)⟩, ⟨138, true, (205601/500000)⟩, ⟨135, true, (11609/20000)⟩, ⟨349, false, (79813/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 36, [30, 74, 17], ⟨189, true, (198451/500000)⟩⟩, ⟨.polynomial 38, [12], ⟨13, true, (50909/125000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (60587/100000)⟩⟩, ⟨.polynomial 39, [12], ⟨145, false, (52411/100000)⟩⟩, ⟨.polynomial 81, [40], ⟨135, false, (215019/250000)⟩⟩, ⟨.polynomial 81, [11], ⟨345, false, (8391/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 89, 93, 48, 41, 15, 46], ⟨146, true, (32763/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [79, 90, 94, 49, 25, 54, 46], ⟨467, true, (201941/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (201941/1000000)⟩, ⟨146, true, (32763/125000)⟩, ⟨345, false, (8391/20000)⟩, ⟨135, false, (215019/250000)⟩, ⟨145, false, (52411/100000)⟩, ⟨134, false, (60587/100000)⟩, ⟨13, true, (50909/125000)⟩, ⟨189, true, (198451/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [80, 91, 95, 50, 19, 14, 8], ⟨156, true, (222769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 92, 96, 51, 19, 13, 8], ⟨169, true, (185583/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [78, 84, 96, 43, 98, 16, 38], ⟨357, true, (162151/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [79, 85, 97, 44, 53, 34, 93], ⟨367, true, (117849/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [80, 86, 98, 45, 24, 17, 15], ⟨378, true, (380699/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [81, 87, 99, 46, 29, 15, 93], ⟨457, true, (20867/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [82, 88, 100, 47, 55, 54, 52], ⟨478, true, (63507/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [83, 89, 101, 48, 42, 5], ⟨679, true, (82891/500000)⟩⟩]
def state38 : List Endpoint := [⟨679, true, (82891/500000)⟩, ⟨478, true, (63507/500000)⟩, ⟨457, true, (20867/100000)⟩, ⟨378, true, (380699/1000000)⟩, ⟨367, true, (117849/1000000)⟩, ⟨357, true, (162151/500000)⟩, ⟨169, true, (185583/500000)⟩, ⟨156, true, (222769/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨679, true, (82891/500000)⟩, ⟨478, true, (63507/500000)⟩, ⟨457, true, (20867/100000)⟩, ⟨378, true, (380699/1000000)⟩, ⟨367, true, (117849/1000000)⟩, ⟨357, true, (162151/500000)⟩, ⟨156, true, (222769/500000)⟩, ⟨467, true, (201941/1000000)⟩, ⟨146, true, (32763/125000)⟩, ⟨345, false, (8391/20000)⟩, ⟨135, false, (215019/250000)⟩, ⟨145, false, (52411/100000)⟩, ⟨134, false, (60587/100000)⟩, ⟨13, true, (50909/125000)⟩, ⟨149, true, (90967/250000)⟩, ⟨145, true, (39413/100000)⟩, ⟨135, true, (11609/20000)⟩, ⟨349, false, (79813/125000)⟩, ⟨349, true, (191739/500000)⟩, ⟨134, true, (47589/100000)⟩, ⟨19, true, (162803/500000)⟩, ⟨15, true, (50909/125000)⟩, ⟨34, true, (405663/1000000)⟩, ⟨689, true, (227199/1000000)⟩, ⟨168, true, (43593/250000)⟩, ⟨47, true, (339211/1000000)⟩, ⟨46, true, (30937/200000)⟩, ⟨136, true, (14383/100000)⟩, ⟨359, true, (75409/500000)⟩, ⟨178, true, (109997/1000000)⟩, ⟨137, true, (174253/1000000)⟩, ⟨379, true, (4257/20000)⟩, ⟨14, true, (395577/1000000)⟩, ⟨345, true, (34981/250000)⟩, ⟨148, true, (176347/1000000)⟩, ⟨347, false, (487681/1000000)⟩, ⟨37, true, (197627/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 38, 39, 44, 46, 47, 48, 51, 52, 56, 67, 68, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [12, 8, 27, 56, 44, 43, 20], ⟨69, false, (330257/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [13, 9, 28, 57, 13], ⟨136, false, (125383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [14, 10, 29, 58, 20, 16], ⟨469, true, (55437/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [38, 10, 7, 59, 25, 39], ⟨36, true, (173403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [39, 11, 8, 60, 23, 34], ⟨136, true, (148229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,8, false⟩, [40, 12, 9, 61, 60, 8], ⟨368, true, (2971/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [41, 13, 10, 62, 18, 57], ⟨146, false, (81547/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,8, false⟩, [42, 14, 11, 63, 45, 41, 36], ⟨168, false, (41011/125000)⟩⟩]
def state39 : List Endpoint := [⟨168, false, (41011/125000)⟩, ⟨146, false, (81547/250000)⟩, ⟨368, true, (2971/31250)⟩, ⟨136, true, (148229/1000000)⟩, ⟨36, true, (173403/1000000)⟩, ⟨469, true, (55437/250000)⟩, ⟨136, false, (125383/500000)⟩, ⟨69, false, (330257/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [25, 5, 62, 64, 21, 40, 28], ⟨16, true, (364159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [19, 58, 39, 14, 48, 47], ⟨378, false, (114177/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [48, 34, 4, 5, 43, 25, 63], ⟨456, true, (146349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 60, 62, 13, 33, 70, 24], ⟨37, true, (107077/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [23, 61, 63, 14, 44, 33], ⟨17, true, (7123/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 62, 64, 15, 22, 25], ⟨347, false, (465301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [25, 63, 65, 16, 33, 30], ⟨137, true, (2343/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [26, 64, 66, 17, 33, 43, 52], ⟨379, false, (350321/1000000)⟩⟩]
def state40 : List Endpoint := [⟨379, false, (350321/1000000)⟩, ⟨137, true, (2343/12500)⟩, ⟨347, false, (465301/1000000)⟩, ⟨17, true, (7123/50000)⟩, ⟨37, true, (107077/250000)⟩, ⟨456, true, (146349/1000000)⟩, ⟨378, false, (114177/200000)⟩, ⟨16, true, (364159/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [27, 65, 67, 18, 27], ⟨457, false, (33811/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [28, 66, 68, 19, 25, 23], ⟨167, true, (62783/500000)⟩⟩, ⟨.polynomial 82, [14, 44, 74], ⟨34, true, (13159/31250)⟩⟩, ⟨.polynomial 0, [6, 76, 65], ⟨19, true, (16423/50000)⟩⟩, ⟨.polynomial 84, [76, 15, 28], ⟨134, true, (503333/1000000)⟩⟩, ⟨.polynomial 44, [77, 25, 28], ⟨347, true, (41279/100000)⟩⟩, ⟨.polynomial 44, [8, 78, 26], ⟨467, false, (63613/250000)⟩⟩, ⟨.polynomial 45, [79, 77, 20], ⟨349, true, (101937/250000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (101937/250000)⟩, ⟨467, false, (63613/250000)⟩, ⟨347, true, (41279/100000)⟩, ⟨134, true, (503333/1000000)⟩, ⟨19, true, (16423/50000)⟩, ⟨34, true, (13159/31250)⟩, ⟨167, true, (62783/500000)⟩, ⟨457, false, (33811/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [29, 9, 73], ⟨135, true, (302371/500000)⟩⟩, ⟨.polynomial 86, [10, 56, 71], ⟨139, true, (49329/100000)⟩⟩, ⟨.polynomial 1, [28, 77, 75], ⟨145, true, (39467/100000)⟩⟩, ⟨.polynomial 100, [9, 73, 27], ⟨169, true, (96087/250000)⟩⟩, ⟨.polynomial 52, [9, 2, 41, 4, 40], ⟨39, true, (123387/200000)⟩⟩, ⟨.polynomial 53, [10, 33, 17, 85, 15], ⟨36, true, (192257/1000000)⟩⟩, ⟨.polynomial 108, [86, 33, 85, 34, 16], ⟨368, true, (19929/200000)⟩⟩, ⟨.polynomial 109, [57, 32, 56, 81, 8], ⟨48, true, (25149/125000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (25149/125000)⟩, ⟨368, true, (19929/200000)⟩, ⟨36, true, (192257/1000000)⟩, ⟨39, true, (123387/200000)⟩, ⟨169, true, (96087/250000)⟩, ⟨145, true, (39467/100000)⟩, ⟨139, true, (49329/100000)⟩, ⟨135, true, (302371/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨48, true, (25149/125000)⟩, ⟨368, true, (19929/200000)⟩, ⟨36, true, (192257/1000000)⟩, ⟨39, true, (123387/200000)⟩, ⟨169, true, (96087/250000)⟩, ⟨145, true, (39467/100000)⟩, ⟨139, true, (49329/100000)⟩, ⟨135, true, (302371/500000)⟩, ⟨349, true, (101937/250000)⟩, ⟨467, false, (63613/250000)⟩, ⟨347, true, (41279/100000)⟩, ⟨134, true, (503333/1000000)⟩, ⟨19, true, (16423/50000)⟩, ⟨34, true, (13159/31250)⟩, ⟨457, false, (33811/100000)⟩, ⟨379, false, (350321/1000000)⟩, ⟨347, false, (465301/1000000)⟩, ⟨37, true, (107077/250000)⟩, ⟨456, true, (146349/1000000)⟩, ⟨378, false, (114177/200000)⟩, ⟨16, true, (364159/1000000)⟩, ⟨168, false, (41011/125000)⟩, ⟨146, false, (81547/250000)⟩, ⟨136, false, (125383/500000)⟩, ⟨69, false, (330257/500000)⟩, ⟨378, true, (380699/1000000)⟩, ⟨367, true, (117849/1000000)⟩, ⟨357, true, (162151/500000)⟩, ⟨156, true, (222769/500000)⟩, ⟨146, true, (32763/125000)⟩, ⟨345, false, (8391/20000)⟩, ⟨135, false, (215019/250000)⟩, ⟨145, false, (52411/100000)⟩, ⟨134, false, (60587/100000)⟩, ⟨13, true, (50909/125000)⟩, ⟨149, true, (90967/250000)⟩, ⟨689, true, (227199/1000000)⟩, ⟨168, true, (43593/250000)⟩, ⟨359, true, (75409/500000)⟩, ⟨139, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 25, 30, 31, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 55, 56, 60, 69, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 4, [11, 51, 53, 5, 30], ⟨148, true, (12441/62500)⟩⟩, ⟨.polynomial 103, [54, 51, 9, 52, 31], ⟨489, true, (55499/500000)⟩⟩, ⟨.polynomial 56, [36, 37, 14, 13, 41], ⟨14, true, (454373/1000000)⟩⟩, ⟨.polynomial 110, [0, 40, 23, 2, 25], ⟨18, true, (116281/250000)⟩⟩, ⟨.polynomial 9, [15, 51, 11, 53, 36], ⟨137, true, (9831/50000)⟩⟩, ⟨.polynomial 111, [4, 9, 40, 42, 27], ⟨189, true, (214531/500000)⟩⟩, ⟨.polynomial 112, [26, 54, 62, 35, 27], ⟨46, true, (2219/12500)⟩⟩, ⟨.polynomial 113, [27, 43, 63, 11, 31], ⟨168, true, (11211/62500)⟩⟩]
def state43 : List Endpoint := [⟨168, true, (11211/62500)⟩, ⟨46, true, (2219/12500)⟩, ⟨189, true, (214531/500000)⟩, ⟨137, true, (9831/50000)⟩, ⟨18, true, (116281/250000)⟩, ⟨14, true, (454373/1000000)⟩, ⟨489, true, (55499/500000)⟩, ⟨148, true, (12441/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 114, [62, 12, 60, 37, 31], ⟨469, true, (47949/200000)⟩⟩, ⟨.polynomial 115, [27, 1, 57, 37, 31], ⟨568, true, (207507/1000000)⟩⟩, ⟨.polynomial 59, [27, 54, 65, 5, 25], ⟨17, true, (1659/10000)⟩⟩, ⟨.polynomial 60, [21, 58, 38, 60, 25], ⟨137, true, (202743/1000000)⟩⟩, ⟨.polynomial 91, [15, 57, 67, 50, 27], ⟨59, true, (25477/125000)⟩⟩, ⟨.polynomial 116, [16, 57, 68, 19, 54], ⟨379, true, (238231/1000000)⟩⟩, ⟨.polynomial 117, [63, 16, 2, 7, 24, 34, 47], ⟨67, true, (168511/500000)⟩⟩, ⟨.polynomial 93, [50, 17, 21, 8, 23, 35, 48], ⟨69, true, (20203/40000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (20203/40000)⟩, ⟨67, true, (168511/500000)⟩, ⟨379, true, (238231/1000000)⟩, ⟨59, true, (25477/125000)⟩, ⟨137, true, (202743/1000000)⟩, ⟨17, true, (1659/10000)⟩, ⟨568, true, (207507/1000000)⟩, ⟨469, true, (47949/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [27, 71, 51, 33, 24, 5, 55], ⟨47, true, (391743/1000000)⟩⟩, ⟨.polynomial 118, [9, 0, 65, 6, 16, 2, 39], ⟨78, true, (468393/1000000)⟩⟩, ⟨.polynomial 119, [72, 0, 44, 18, 28, 74, 27], ⟨38, true, (207623/500000)⟩⟩, ⟨.polynomial 120, [26, 74, 66, 22, 7, 6, 60], ⟨357, true, (357489/1000000)⟩⟩, ⟨.polynomial 121, [9, 28, 64, 33, 75, 31, 36], ⟨19, true, (10317/31250)⟩⟩, ⟨.polynomial 96, [18, 73, 56, 23, 0, 75, 44], ⟨49, true, (284959/500000)⟩⟩, ⟨.polynomial 122, [18, 74, 16, 24, 1, 23, 62], ⟨136, true, (90499/500000)⟩⟩, ⟨.polynomial 66, [71, 40, 79, 33, 23, 49, 42], ⟨46, true, (178551/1000000)⟩⟩]
def state45 : List Endpoint := [⟨46, true, (178551/1000000)⟩, ⟨136, true, (90499/500000)⟩, ⟨49, true, (284959/500000)⟩, ⟨19, true, (10317/31250)⟩, ⟨357, true, (357489/1000000)⟩, ⟨38, true, (207623/500000)⟩, ⟨78, true, (468393/1000000)⟩, ⟨47, true, (391743/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨46, true, (178551/1000000)⟩, ⟨136, true, (90499/500000)⟩, ⟨49, true, (284959/500000)⟩, ⟨19, true, (10317/31250)⟩, ⟨357, true, (357489/1000000)⟩, ⟨38, true, (207623/500000)⟩, ⟨69, true, (20203/40000)⟩, ⟨379, true, (238231/1000000)⟩, ⟨137, true, (202743/1000000)⟩, ⟨17, true, (1659/10000)⟩, ⟨568, true, (207507/1000000)⟩, ⟨469, true, (47949/200000)⟩, ⟨168, true, (11211/62500)⟩, ⟨14, true, (454373/1000000)⟩, ⟨489, true, (55499/500000)⟩, ⟨148, true, (12441/62500)⟩, ⟨368, true, (19929/200000)⟩, ⟨39, true, (123387/200000)⟩, ⟨145, true, (39467/100000)⟩, ⟨139, true, (49329/100000)⟩, ⟨135, true, (302371/500000)⟩, ⟨349, true, (101937/250000)⟩, ⟨347, true, (41279/100000)⟩, ⟨379, false, (350321/1000000)⟩, ⟨347, false, (465301/1000000)⟩, ⟨37, true, (107077/250000)⟩, ⟨16, true, (364159/1000000)⟩, ⟨146, false, (81547/250000)⟩, ⟨378, true, (380699/1000000)⟩, ⟨135, false, (215019/250000)⟩, ⟨134, false, (60587/100000)⟩, ⟨13, true, (50909/125000)⟩, ⟨149, true, (90967/250000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 8, 10, 12, 13, 14, 15, 16, 21, 22, 23, 25, 27, 29, 30, 31, 32, 34, 39, 40, 41, 44, 46, 49, 55, 57, 58, 59, 64, 65, 66, 67, 68, 70, 71, 72, 75, 76, 78, 79, 80] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 106, [18, 28, 15, 4, 41, 8, 24], ⟨158, true, (258183/500000)⟩⟩, ⟨.polynomial 123, [16, 8, 15, 9, 33, 29, 25], ⟨189, true, (111997/250000)⟩⟩, ⟨.polynomial 124, [14, 23, 42, 21, 17, 44, 29], ⟨389, true, (421623/1000000)⟩⟩, ⟨.polynomial 68, [8, 35, 0, 16, 20, 18, 36], ⟨134, true, (265531/500000)⟩⟩, ⟨.polynomial 125, [37, 31, 49, 36, 10, 19, 17], ⟨689, false, (8337/25000)⟩⟩, ⟨.polynomial 126, [36, 16, 24, 5, 8, 48, 32], ⟨39, true, (663489/1000000)⟩⟩, ⟨.polynomial 127, [31, 44, 50, 26, 0, 45, 41], ⟨379, true, (239061/1000000)⟩⟩, ⟨.polynomial 127, [32, 45, 51, 27, 1, 46, 30], ⟨15, true, (450381/1000000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (450381/1000000)⟩, ⟨379, true, (239061/1000000)⟩, ⟨39, true, (663489/1000000)⟩, ⟨689, false, (8337/25000)⟩, ⟨134, true, (265531/500000)⟩, ⟨389, true, (421623/1000000)⟩, ⟨189, true, (111997/250000)⟩, ⟨158, true, (258183/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 128, [13, 46, 5, 0, 2, 7, 41], ⟨135, true, (325793/500000)⟩⟩, ⟨.polynomial 69, [31, 47, 2, 27, 30, 48, 38], ⟨479, true, (24803/125000)⟩⟩, ⟨.polynomial 129, [31, 55, 12, 26, 4, 50, 5], ⟨34, true, (469037/1000000)⟩⟩, ⟨.polynomial 23, [2, 56, 3, 27, 42, 21, 47], ⟨168, true, (108379/500000)⟩⟩, ⟨.polynomial 72, [44, 28, 31, 52, 33, 0, 42], ⟨689, true, (1759/6250)⟩⟩, ⟨.polynomial 130, [2, 50, 9, 57, 44, 3, 36], ⟨14, true, (248089/500000)⟩⟩, ⟨.polynomial 131, [0, 1, 40, 28, 14, 12, 47], ⟨146, true, (296697/1000000)⟩⟩, ⟨.polynomial 99, [58, 16, 0], ⟨134, true, (114139/200000)⟩⟩]
def state47 : List Endpoint := [⟨134, true, (114139/200000)⟩, ⟨146, true, (296697/1000000)⟩, ⟨14, true, (248089/500000)⟩, ⟨689, true, (1759/6250)⟩, ⟨168, true, (108379/500000)⟩, ⟨34, true, (469037/1000000)⟩, ⟨479, true, (24803/125000)⟩, ⟨135, true, (325793/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨134, true, (114139/200000)⟩, ⟨34, true, (469037/1000000)⟩, ⟨17, true, (1659/10000)⟩, ⟨469, true, (47949/200000)⟩, ⟨347, false, (465301/1000000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨179, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 5, 25, 27, 40, 50, 53, 58, 59, 60] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [8, 7, 3], ⟨349, true, (85149/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [6, 7, 10, 3, 2, 1, 0], ⟨347, true, (466137/1000000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (466137/1000000)⟩, ⟨349, true, (85149/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 0) (u := 6) (low := (466137/1000000)) (high := (465301/1000000))
    hstate48 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmpm
