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

/-! The scalar contradiction of the CR/SH route Rpmmpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmppm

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

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (5,6,2) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (76042307598799/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (76042307598799/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-76042307598799/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (261241060287/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-261241060287/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,7,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,7,6,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 52, 34], ⟨36, false, (376583/1000000)⟩⟩, ⟨.polynomial 1, [63, 57, 61, 60, 16], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [44, 30, 41, 33, 10], ⟨148, true, (69757/500000)⟩⟩, ⟨.polynomial 3, [62, 34, 59, 46, 9], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 4, [64, 35, 60, 51, 13], ⟨14, true, (10903/62500)⟩⟩, ⟨.polynomial 5, [52, 25, 50, 31, 6], ⟨127, true, (29791/250000)⟩⟩, ⟨.polynomial 6, [48, 26, 43, 32, 7], ⟨137, true, (155083/1000000)⟩⟩, ⟨.polynomial 7, [64, 35, 62, 46, 12], ⟨48, true, (98491/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (98491/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨127, true, (29791/250000)⟩, ⟨14, true, (10903/62500)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (69757/500000)⟩, ⟨13, true, (54497/500000)⟩, ⟨36, false, (376583/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 58, 41, 0, 46, 60, 20], ⟨469, true, (108523/1000000)⟩⟩, ⟨.polynomial 9, [71, 39, 68, 55, 70, 50, 19], ⟨46, true, (49177/500000)⟩⟩, ⟨.polynomial 10, [69, 36, 66, 50, 8, 39, 16], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 11, [54, 63, 7, 45, 70, 35, 25], ⟨568, true, (6057/62500)⟩⟩, ⟨.polynomial 12, [49, 64, 68, 46, 10, 0, 25], ⟨168, true, (48927/500000)⟩⟩, ⟨.polynomial 13, [56, 0, 44, 47, 50, 37, 20], ⟨568, true, (12449/125000)⟩⟩, ⟨.polynomial 14, [72, 4, 55], ⟨34, true, (142177/500000)⟩⟩, ⟨.polynomial 15, [4, 66, 37], ⟨49, true, (171287/500000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (171287/500000)⟩, ⟨34, true, (142177/500000)⟩, ⟨568, true, (12449/125000)⟩, ⟨168, true, (48927/500000)⟩, ⟨568, true, (6057/62500)⟩, ⟨47, true, (78287/500000)⟩, ⟨46, true, (49177/500000)⟩, ⟨469, true, (108523/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 10, 36], ⟨125, true, (76291/250000)⟩⟩, ⟨.polynomial 17, [58, 50, 8], ⟨349, true, (294523/1000000)⟩⟩, ⟨.polynomial 18, [54, 52, 5], ⟨138, true, (141927/500000)⟩⟩, ⟨.polynomial 19, [12, 51, 36], ⟨139, true, (341083/1000000)⟩⟩, ⟨.polynomial 20, [60, 28], ⟨357, true, (18841/125000)⟩⟩, ⟨.polynomial 21, [70], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 22, [78], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 23, [54], ⟨134, false, (721/1000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (18841/125000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨138, true, (141927/500000)⟩, ⟨349, true, (294523/1000000)⟩, ⟨125, true, (76291/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [36, 58, 76, 82, 19, 66, 21], ⟨146, true, (192741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [37, 59, 77, 83, 14, 65, 48], ⟨467, true, (8391/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [38, 60, 78, 84, 10, 8, 47], ⟨469, true, (16757/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [38, 68, 73, 75, 21, 20, 53], ⟨167, true, (21087/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 64, 69, 31, 28], ⟨169, false, (73161/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 49, 22, 8, 68, 57, 26], ⟨478, true, (50499/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [34, 17, 64, 66, 73, 61, 58], ⟨456, true, (24479/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [34, 48, 63, 24, 74, 62, 58], ⟨457, true, (122181/1000000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (122181/1000000)⟩, ⟨456, true, (24479/200000)⟩, ⟨478, true, (50499/500000)⟩, ⟨169, false, (73161/125000)⟩, ⟨167, true, (21087/200000)⟩, ⟨469, true, (16757/100000)⟩, ⟨467, true, (8391/62500)⟩, ⟨146, true, (192741/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨457, true, (122181/1000000)⟩, ⟨456, true, (24479/200000)⟩, ⟨478, true, (50499/500000)⟩, ⟨169, false, (73161/125000)⟩, ⟨167, true, (21087/200000)⟩, ⟨469, true, (16757/100000)⟩, ⟨467, true, (8391/62500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨138, true, (141927/500000)⟩, ⟨125, true, (76291/250000)⟩, ⟨34, true, (142177/500000)⟩, ⟨568, true, (12449/125000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨36, false, (376583/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 17, 18, 25, 31, 32, 33, 34, 35, 36, 37, 38, 40, 43, 44, 45, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 69, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 91, 92, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 32, 36, 0, 13, 60, 8], ⟨37, true, (160261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [19, 33, 37, 1, 52, 13], ⟨127, true, (59761/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 34, 38, 2, 26, 9], ⟨347, false, (281707/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 31, 32, 7, 42, 4, 40], ⟨457, true, (5089/40000)⟩⟩, ⟨.polynomial 24, [64, 30], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 25, [4, 59, 45], ⟨39, true, (253261/500000)⟩⟩, ⟨.polynomial 26, [55, 4, 38], ⟨125, true, (152761/500000)⟩⟩, ⟨.polynomial 27, [53, 50, 13], ⟨347, true, (5004/15625)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (5004/15625)⟩, ⟨125, true, (152761/500000)⟩, ⟨39, true, (253261/500000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨457, true, (5089/40000)⟩, ⟨347, false, (281707/500000)⟩, ⟨127, true, (59761/500000)⟩, ⟨37, true, (160261/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [54, 49, 13], ⟨349, true, (35357/100000)⟩⟩, ⟨.polynomial 29, [5, 45, 41], ⟨145, true, (12529/40000)⟩⟩, ⟨.polynomial 30, [69, 51, 4, 52, 29], ⟨36, true, (52937/500000)⟩⟩, ⟨.polynomial 31, [64, 21, 20, 2, 18], ⟨239, true, (67201/250000)⟩⟩, ⟨.polynomial 32, [60, 23, 57, 56, 19], ⟨358, true, (7309/62500)⟩⟩, ⟨.polynomial 33, [60, 56, 59, 28, 10], ⟨136, true, (9601/100000)⟩⟩, ⟨.polynomial 2, [61, 52, 59, 4, 38], ⟨148, true, (73141/500000)⟩⟩, ⟨.polynomial 34, [23, 5, 73, 62, 38], ⟨14, true, (47097/200000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (47097/200000)⟩, ⟨148, true, (73141/500000)⟩, ⟨136, true, (9601/100000)⟩, ⟨358, true, (7309/62500)⟩, ⟨239, true, (67201/250000)⟩, ⟨36, true, (52937/500000)⟩, ⟨145, true, (12529/40000)⟩, ⟨349, true, (35357/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [67, 48, 9, 52, 34], ⟨127, true, (5979/50000)⟩⟩, ⟨.polynomial 7, [76, 55, 12, 62, 39], ⟨48, true, (103709/1000000)⟩⟩, ⟨.polynomial 35, [52, 12, 73, 9, 0, 59, 37], ⟨46, true, (129903/1000000)⟩⟩, ⟨.polynomial 36, [79, 4, 6, 3, 78, 9, 26], ⟨58, true, (53373/200000)⟩⟩, ⟨.polynomial 10, [80, 56, 78, 12, 28, 16, 43], ⟨47, true, (198639/1000000)⟩⟩, ⟨.polynomial 37, [13, 52, 61, 11, 12, 53, 44], ⟨479, true, (10473/100000)⟩⟩, ⟨.polynomial 12, [66, 77, 80, 64, 30, 36, 49], ⟨168, true, (23501/200000)⟩⟩, ⟨.polynomial 13, [71, 0, 13, 65, 67, 57, 30], ⟨568, true, (128851/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (128851/1000000)⟩, ⟨168, true, (23501/200000)⟩, ⟨479, true, (10473/100000)⟩, ⟨47, true, (198639/1000000)⟩, ⟨58, true, (53373/200000)⟩, ⟨46, true, (129903/1000000)⟩, ⟨48, true, (103709/1000000)⟩, ⟨127, true, (5979/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [59, 66, 34, 58, 15, 1, 31], ⟨689, true, (68803/500000)⟩⟩, ⟨.polynomial 14, [14, 6, 71], ⟨34, true, (328777/1000000)⟩⟩, ⟨.polynomial 39, [15, 81, 68], ⟨38, true, (145937/500000)⟩⟩, ⟨.polynomial 15, [6, 81, 5], ⟨49, true, (396369/1000000)⟩⟩, ⟨.polynomial 16, [77, 11, 60], ⟨125, true, (15279/50000)⟩⟩, ⟨.polynomial 18, [15, 71, 6], ⟨138, true, (61303/200000)⟩⟩, ⟨.polynomial 40, [38, 46], ⟨16, true, (35259/200000)⟩⟩, ⟨.polynomial 20, [23, 55], ⟨357, true, (21627/125000)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (21627/125000)⟩, ⟨16, true, (35259/200000)⟩, ⟨138, true, (61303/200000)⟩, ⟨125, true, (15279/50000)⟩, ⟨49, true, (396369/1000000)⟩, ⟨38, true, (145937/500000)⟩, ⟨34, true, (328777/1000000)⟩, ⟨689, true, (68803/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 23, [22], ⟨134, false, (27471/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 75, 88, 22, 17, 80, 18], ⟨146, true, (207361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 76, 89, 23, 13, 26, 36], ⟨467, true, (19173/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [61, 77, 90, 24, 7, 26, 68], ⟨469, true, (11639/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [61, 82, 86, 88, 19, 51, 72], ⟨167, true, (105493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 23, 83, 57, 54], ⟨169, false, (36221/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 70, 53, 6, 83, 76, 23], ⟨478, true, (103517/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [60, 16, 81, 25, 87, 29, 77], ⟨456, true, (127877/1000000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (127877/1000000)⟩, ⟨478, true, (103517/1000000)⟩, ⟨169, false, (36221/62500)⟩, ⟨167, true, (105493/1000000)⟩, ⟨469, true, (11639/62500)⟩, ⟨467, true, (19173/125000)⟩, ⟨146, true, (207361/1000000)⟩, ⟨134, false, (27471/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (127877/1000000)⟩, ⟨478, true, (103517/1000000)⟩, ⟨169, false, (36221/62500)⟩, ⟨167, true, (105493/1000000)⟩, ⟨469, true, (11639/62500)⟩, ⟨467, true, (19173/125000)⟩, ⟨134, false, (27471/40000)⟩, ⟨16, true, (35259/200000)⟩, ⟨138, true, (61303/200000)⟩, ⟨125, true, (15279/50000)⟩, ⟨38, true, (145937/500000)⟩, ⟨34, true, (328777/1000000)⟩, ⟨689, true, (68803/500000)⟩, ⟨568, true, (128851/1000000)⟩, ⟨479, true, (10473/100000)⟩, ⟨58, true, (53373/200000)⟩, ⟨46, true, (129903/1000000)⟩, ⟨239, true, (67201/250000)⟩, ⟨145, true, (12529/40000)⟩, ⟨39, true, (253261/500000)⟩, ⟨457, true, (5089/40000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 28, 30, 34, 36, 48, 49, 50, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [27, 12, 47, 48, 10, 19], ⟨36, true, (107609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 41, 44, 21, 12, 65, 22], ⟨37, true, (327727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [28, 42, 45, 22, 59, 11], ⟨127, true, (119589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [29, 43, 46, 23, 35, 9], ⟨347, false, (54029/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [29, 41, 18, 47, 62, 26, 21], ⟨237, true, (8511/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 41, 42, 8, 23, 5, 49], ⟨457, true, (133937/1000000)⟩⟩, ⟨.polynomial 41, [5, 22, 58], ⟨34, true, (20657/62500)⟩⟩, ⟨.polynomial 0, [6, 67, 55], ⟨38, true, (293609/1000000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (293609/1000000)⟩, ⟨34, true, (20657/62500)⟩, ⟨457, true, (133937/1000000)⟩, ⟨237, true, (8511/31250)⟩, ⟨347, false, (54029/100000)⟩, ⟨127, true, (119589/1000000)⟩, ⟨37, true, (327727/1000000)⟩, ⟨36, true, (107609/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [6, 67, 54], ⟨39, true, (513727/1000000)⟩⟩, ⟨.polynomial 26, [64, 6, 49], ⟨125, true, (305589/1000000)⟩⟩, ⟨.polynomial 27, [62, 59, 15], ⟨347, true, (42423/125000)⟩⟩, ⟨.polynomial 28, [63, 58, 15], ⟨349, true, (5816/15625)⟩⟩, ⟨.polynomial 29, [6, 55, 52], ⟨145, true, (319937/1000000)⟩⟩, ⟨.polynomial 42, [6, 62, 11, 65, 9], ⟨36, true, (56651/500000)⟩⟩, ⟨.polynomial 31, [72, 37, 36, 2, 20], ⟨239, true, (144889/500000)⟩⟩, ⟨.polynomial 43, [73, 64, 10, 67, 11], ⟨236, true, (11863/125000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (11863/125000)⟩, ⟨239, true, (144889/500000)⟩, ⟨36, true, (56651/500000)⟩, ⟨145, true, (319937/1000000)⟩, ⟨349, true, (5816/15625)⟩, ⟨347, true, (42423/125000)⟩, ⟨125, true, (305589/1000000)⟩, ⟨39, true, (513727/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [70, 24, 67, 66, 22], ⟨358, true, (126847/1000000)⟩⟩, ⟨.polynomial 33, [70, 66, 69, 41, 13], ⟨136, true, (100119/1000000)⟩⟩, ⟨.polynomial 2, [71, 63, 69, 5, 50], ⟨148, true, (147609/1000000)⟩⟩, ⟨.polynomial 34, [40, 6, 82, 72, 50], ⟨14, true, (118811/500000)⟩⟩, ⟨.polynomial 5, [77, 60, 10, 63, 46], ⟨127, true, (119591/1000000)⟩⟩, ⟨.polynomial 7, [13, 66, 36, 72, 51], ⟨48, true, (13853/125000)⟩⟩, ⟨.polynomial 35, [64, 13, 82, 10, 0, 69, 49], ⟨46, true, (134347/1000000)⟩⟩, ⟨.polynomial 36, [87, 4, 6, 3, 15, 10, 29], ⟨58, true, (29451/100000)⟩⟩]
def state11 : List Endpoint := [⟨58, true, (29451/100000)⟩, ⟨46, true, (134347/1000000)⟩, ⟨48, true, (13853/125000)⟩, ⟨127, true, (119591/1000000)⟩, ⟨14, true, (118811/500000)⟩, ⟨148, true, (147609/1000000)⟩, ⟨136, true, (100119/1000000)⟩, ⟨358, true, (126847/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 10, [88, 67, 87, 13, 45, 18, 55], ⟨47, true, (41373/200000)⟩⟩, ⟨.polynomial 37, [14, 64, 71, 12, 13, 65, 56], ⟨479, true, (109451/1000000)⟩⟩, ⟨.polynomial 12, [76, 86, 89, 74, 47, 39, 61], ⟨168, true, (63409/500000)⟩⟩, ⟨.polynomial 13, [81, 0, 14, 75, 77, 69, 33], ⟨568, true, (2154/15625)⟩⟩, ⟨.polynomial 14, [14, 5, 80], ⟨34, true, (340649/1000000)⟩⟩, ⟨.polynomial 15, [4, 88, 3], ⟨49, true, (102329/250000)⟩⟩, ⟨.polynomial 44, [14, 86, 82], ⟨234, true, (35113/125000)⟩⟩, ⟨.polynomial 16, [86, 10, 71], ⟨125, true, (305591/1000000)⟩⟩]
def state12 : List Endpoint := [⟨125, true, (305591/1000000)⟩, ⟨234, true, (35113/125000)⟩, ⟨49, true, (102329/250000)⟩, ⟨34, true, (340649/1000000)⟩, ⟨568, true, (2154/15625)⟩, ⟨168, true, (63409/500000)⟩, ⟨479, true, (109451/1000000)⟩, ⟨47, true, (41373/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 18, [14, 80, 5], ⟨138, true, (319937/1000000)⟩⟩, ⟨.polynomial 20, [22, 65], ⟨357, true, (3667/20000)⟩⟩, ⟨.polynomial 21, [3], ⟨123, true, (35113/125000)⟩⟩, ⟨.polynomial 23, [22], ⟨134, false, (680063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 84, 96, 22, 16, 89, 17], ⟨146, true, (208603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [71, 85, 97, 23, 12, 26, 38], ⟨467, true, (19949/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [72, 86, 98, 24, 8, 26, 79], ⟨469, true, (23931/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [72, 91, 95, 23, 7, 89, 26], ⟨156, true, (339229/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (339229/1000000)⟩, ⟨469, true, (23931/125000)⟩, ⟨467, true, (19949/125000)⟩, ⟨146, true, (208603/1000000)⟩, ⟨134, false, (680063/1000000)⟩, ⟨123, true, (35113/125000)⟩, ⟨357, true, (3667/20000)⟩, ⟨138, true, (319937/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨156, true, (339229/1000000)⟩, ⟨469, true, (23931/125000)⟩, ⟨467, true, (19949/125000)⟩, ⟨146, true, (208603/1000000)⟩, ⟨134, false, (680063/1000000)⟩, ⟨123, true, (35113/125000)⟩, ⟨357, true, (3667/20000)⟩, ⟨138, true, (319937/1000000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨234, true, (35113/125000)⟩, ⟨34, true, (340649/1000000)⟩, ⟨568, true, (2154/15625)⟩, ⟨168, true, (63409/500000)⟩, ⟨479, true, (109451/1000000)⟩, ⟨58, true, (29451/100000)⟩, ⟨46, true, (134347/1000000)⟩, ⟨127, true, (119591/1000000)⟩, ⟨148, true, (147609/1000000)⟩, ⟨136, true, (100119/1000000)⟩, ⟨236, true, (11863/125000)⟩, ⟨239, true, (144889/500000)⟩, ⟨145, true, (319937/1000000)⟩, ⟨457, true, (133937/1000000)⟩, ⟨237, true, (8511/31250)⟩, ⟨347, false, (54029/100000)⟩, ⟨37, true, (327727/1000000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 21, 22, 24, 25, 27, 34, 35, 36, 38, 47, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [38, 56, 59, 19, 16, 29, 47], ⟨167, true, (21099/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 4, 19, 57, 34, 31], ⟨169, false, (57771/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [26, 4, 55, 58, 12, 27], ⟨36, true, (115047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [27, 5, 56, 59, 12, 26], ⟨236, true, (95231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [28, 6, 57, 60, 8, 51], ⟨146, false, (429937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 50, 34, 11, 60, 54, 22], ⟨478, true, (104423/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [40, 18, 58, 24, 64, 27, 55], ⟨456, true, (129193/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 52, 54, 29, 17, 73, 34], ⟨37, true, (82413/250000)⟩⟩]
def state14 : List Endpoint := [⟨37, true, (82413/250000)⟩, ⟨456, true, (129193/1000000)⟩, ⟨478, true, (104423/1000000)⟩, ⟨146, false, (429937/1000000)⟩, ⟨236, true, (95231/1000000)⟩, ⟨36, true, (115047/1000000)⟩, ⟨169, false, (57771/100000)⟩, ⟨167, true, (21099/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 53, 55, 30, 45, 12], ⟨347, false, (107151/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [39, 51, 22, 56, 18, 14, 29], ⟨237, true, (70589/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 51, 52, 9, 31, 3, 58], ⟨457, true, (67679/500000)⟩⟩, ⟨.polynomial 41, [8, 26, 67], ⟨34, true, (171197/500000)⟩⟩, ⟨.polynomial 0, [9, 74, 64], ⟨38, true, (301047/1000000)⟩⟩, ⟨.polynomial 25, [5, 74, 63], ⟨39, true, (128913/250000)⟩⟩, ⟨.polynomial 45, [10, 73, 70], ⟨234, true, (281231/1000000)⟩⟩, ⟨.polynomial 27, [71, 68, 17], ⟨347, true, (43199/125000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (43199/125000)⟩, ⟨234, true, (281231/1000000)⟩, ⟨39, true, (128913/250000)⟩, ⟨38, true, (301047/1000000)⟩, ⟨34, true, (171197/500000)⟩, ⟨457, true, (67679/500000)⟩, ⟨237, true, (70589/250000)⟩, ⟨347, false, (107151/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [72, 67, 17], ⟨349, true, (47181/125000)⟩⟩, ⟨.polynomial 29, [6, 64, 62], ⟨145, true, (160679/500000)⟩⟩, ⟨.polynomial 46, [17, 60, 59], ⟨169, true, (58299/200000)⟩⟩, ⟨.polynomial 42, [7, 72, 11, 75, 10], ⟨36, true, (58329/500000)⟩⟩, ⟨.polynomial 31, [5, 48, 25, 3, 24], ⟨239, true, (296957/1000000)⟩⟩, ⟨.polynomial 43, [6, 74, 11, 77, 12], ⟨236, true, (97831/1000000)⟩⟩, ⟨.polynomial 32, [80, 29, 77, 76, 26], ⟨358, true, (130537/1000000)⟩⟩, ⟨.polynomial 33, [80, 76, 79, 52, 14], ⟨136, true, (50483/500000)⟩⟩]
def state16 : List Endpoint := [⟨136, true, (50483/500000)⟩, ⟨358, true, (130537/1000000)⟩, ⟨236, true, (97831/1000000)⟩, ⟨239, true, (296957/1000000)⟩, ⟨36, true, (58329/500000)⟩, ⟨169, true, (58299/200000)⟩, ⟨145, true, (160679/500000)⟩, ⟨349, true, (47181/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 2, [81, 73, 79, 6, 61], ⟨148, true, (14789/100000)⟩⟩, ⟨.polynomial 47, [80, 73, 8, 74, 62], ⟨489, true, (93023/1000000)⟩⟩, ⟨.polynomial 34, [53, 8, 91, 83, 62], ⟨14, true, (119037/500000)⟩⟩, ⟨.polynomial 7, [14, 76, 41, 82, 62], ⟨48, true, (117761/1000000)⟩⟩, ⟨.polynomial 35, [74, 14, 90, 11, 0, 79, 60], ⟨46, true, (68123/500000)⟩⟩, ⟨.polynomial 36, [95, 4, 6, 2, 16, 11, 33], ⟨58, true, (15157/50000)⟩⟩, ⟨.polynomial 10, [96, 77, 95, 14, 57, 19, 66], ⟨47, true, (209293/1000000)⟩⟩, ⟨.polynomial 37, [15, 75, 81, 13, 14, 76, 67], ⟨479, true, (22163/200000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (22163/200000)⟩, ⟨47, true, (209293/1000000)⟩, ⟨58, true, (15157/50000)⟩, ⟨46, true, (68123/500000)⟩, ⟨48, true, (117761/1000000)⟩, ⟨14, true, (119037/500000)⟩, ⟨489, true, (93023/1000000)⟩, ⟨148, true, (14789/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [90, 44, 81, 8, 87, 32, 27], ⟨358, true, (131649/1000000)⟩⟩, ⟨.polynomial 12, [87, 95, 98, 85, 60, 44, 73], ⟨168, true, (25937/200000)⟩⟩, ⟨.polynomial 13, [92, 0, 16, 86, 88, 80, 38], ⟨568, true, (139931/1000000)⟩⟩, ⟨.polynomial 14, [15, 6, 91], ⟨34, true, (21619/62500)⟩⟩, ⟨.polynomial 15, [5, 97, 4], ⟨49, true, (103277/250000)⟩⟩, ⟨.polynomial 44, [15, 96, 93], ⟨234, true, (283831/1000000)⟩⟩, ⟨.polynomial 20, [22, 75], ⟨357, true, (11669/62500)⟩⟩, ⟨.polynomial 21, [1], ⟨123, true, (283831/1000000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (283831/1000000)⟩, ⟨357, true, (11669/62500)⟩, ⟨234, true, (283831/1000000)⟩, ⟨49, true, (103277/250000)⟩, ⟨34, true, (21619/62500)⟩, ⟨568, true, (139931/1000000)⟩, ⟨168, true, (25937/200000)⟩, ⟨358, true, (131649/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨123, true, (283831/1000000)⟩, ⟨357, true, (11669/62500)⟩, ⟨234, true, (283831/1000000)⟩, ⟨49, true, (103277/250000)⟩, ⟨34, true, (21619/62500)⟩, ⟨568, true, (139931/1000000)⟩, ⟨168, true, (25937/200000)⟩, ⟨358, true, (131649/1000000)⟩, ⟨479, true, (22163/200000)⟩, ⟨47, true, (209293/1000000)⟩, ⟨58, true, (15157/50000)⟩, ⟨46, true, (68123/500000)⟩, ⟨14, true, (119037/500000)⟩, ⟨489, true, (93023/1000000)⟩, ⟨148, true, (14789/100000)⟩, ⟨136, true, (50483/500000)⟩, ⟨236, true, (97831/1000000)⟩, ⟨239, true, (296957/1000000)⟩, ⟨36, true, (58329/500000)⟩, ⟨169, true, (58299/200000)⟩, ⟨145, true, (160679/500000)⟩, ⟨349, true, (47181/125000)⟩, ⟨347, true, (43199/125000)⟩, ⟨457, true, (67679/500000)⟩, ⟨237, true, (70589/250000)⟩, ⟨347, false, (107151/200000)⟩, ⟨37, true, (82413/250000)⟩, ⟨478, true, (104423/1000000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 34, 39, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [20], ⟨134, false, (339321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [44, 57, 67, 19, 13, 62, 15], ⟨146, true, (104433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [45, 58, 68, 20, 11, 24, 29], ⟨467, true, (80813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [46, 59, 69, 21, 6, 24, 16], ⟨469, true, (96477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 64, 67, 20, 33, 62, 24], ⟨156, true, (339503/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 20, 65, 42, 39], ⟨169, false, (577323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [31, 3, 63, 66, 10, 32], ⟨36, true, (117267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [32, 4, 64, 67, 9, 31], ⟨236, true, (49141/500000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (49141/500000)⟩, ⟨36, true, (117267/1000000)⟩, ⟨169, false, (577323/1000000)⟩, ⟨156, true, (339503/1000000)⟩, ⟨469, true, (96477/500000)⟩, ⟨467, true, (80813/500000)⟩, ⟨146, true, (104433/500000)⟩, ⟨134, false, (339321/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [33, 5, 65, 68, 7, 59], ⟨146, false, (106723/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 58, 42, 10, 68, 62, 23], ⟨478, true, (26173/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [48, 16, 66, 25, 72, 30, 63], ⟨456, true, (16189/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 60, 62, 34, 15, 81, 42], ⟨37, true, (41313/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 61, 63, 35, 53, 11], ⟨347, false, (106959/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [47, 59, 21, 64, 15, 13, 30], ⟨237, true, (285979/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 59, 60, 42, 34, 3, 66], ⟨457, true, (135667/1000000)⟩⟩, ⟨.polynomial 41, [8, 26, 75], ⟨34, true, (346513/1000000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (346513/1000000)⟩, ⟨457, true, (135667/1000000)⟩, ⟨237, true, (285979/1000000)⟩, ⟨347, false, (106959/200000)⟩, ⟨37, true, (41313/125000)⟩, ⟨456, true, (16189/125000)⟩, ⟨478, true, (26173/250000)⟩, ⟨146, false, (106723/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 0, [9, 82, 72], ⟨38, true, (303267/1000000)⟩⟩, ⟨.polynomial 25, [5, 82, 71], ⟨39, true, (64563/125000)⟩⟩, ⟨.polynomial 45, [10, 81, 78], ⟨234, true, (142141/500000)⟩⟩, ⟨.polynomial 27, [79, 76, 16], ⟨347, true, (173813/500000)⟩⟩, ⟨.polynomial 28, [80, 75, 16], ⟨349, true, (189477/500000)⟩⟩, ⟨.polynomial 29, [6, 72, 70], ⟨145, true, (321667/1000000)⟩⟩, ⟨.polynomial 42, [6, 79, 10, 82, 9], ⟨36, true, (29433/250000)⟩⟩, ⟨.polynomial 31, [4, 55, 23, 2, 22], ⟨239, true, (30137/100000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (30137/100000)⟩, ⟨36, true, (29433/250000)⟩, ⟨145, true, (321667/1000000)⟩, ⟨349, true, (189477/500000)⟩, ⟨347, true, (173813/500000)⟩, ⟨234, true, (142141/500000)⟩, ⟨39, true, (64563/125000)⟩, ⟨38, true, (303267/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [5, 81, 10, 84, 11], ⟨236, true, (99167/1000000)⟩⟩, ⟨.polynomial 33, [86, 82, 85, 58, 12], ⟨136, true, (25287/250000)⟩⟩, ⟨.polynomial 2, [87, 79, 85, 4, 67], ⟨148, true, (147951/1000000)⟩⟩, ⟨.polynomial 47, [86, 79, 6, 80, 68], ⟨489, true, (93321/1000000)⟩⟩, ⟨.polynomial 34, [59, 6, 97, 89, 68], ⟨14, true, (238173/1000000)⟩⟩, ⟨.polynomial 7, [12, 82, 39, 88, 68], ⟨48, true, (119907/1000000)⟩⟩, ⟨.polynomial 35, [80, 12, 96, 9, 0, 85, 66], ⟨46, true, (136853/1000000)⟩⟩, ⟨.polynomial 36, [101, 4, 38, 2, 14, 9, 30], ⟨58, true, (305421/1000000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (305421/1000000)⟩, ⟨46, true, (136853/1000000)⟩, ⟨48, true, (119907/1000000)⟩, ⟨14, true, (238173/1000000)⟩, ⟨489, true, (93321/1000000)⟩, ⟨148, true, (147951/1000000)⟩, ⟨136, true, (25287/250000)⟩, ⟨236, true, (99167/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨58, true, (305421/1000000)⟩, ⟨46, true, (136853/1000000)⟩, ⟨14, true, (238173/1000000)⟩, ⟨489, true, (93321/1000000)⟩, ⟨148, true, (147951/1000000)⟩, ⟨136, true, (25287/250000)⟩, ⟨236, true, (99167/1000000)⟩, ⟨239, true, (30137/100000)⟩, ⟨36, true, (29433/250000)⟩, ⟨145, true, (321667/1000000)⟩, ⟨349, true, (189477/500000)⟩, ⟨347, true, (173813/500000)⟩, ⟨457, true, (135667/1000000)⟩, ⟨237, true, (285979/1000000)⟩, ⟨347, false, (106959/200000)⟩, ⟨37, true, (41313/125000)⟩, ⟨478, true, (26173/250000)⟩, ⟨146, false, (106723/250000)⟩, ⟨156, true, (339503/1000000)⟩, ⟨134, false, (339321/500000)⟩, ⟨568, true, (139931/1000000)⟩, ⟨168, true, (25937/200000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 22, 23, 27, 31, 37, 38, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [65, 46, 64, 11, 26, 12, 35], ⟨47, true, (210039/1000000)⟩⟩, ⟨.polynomial 37, [12, 44, 50, 10, 11, 45, 36], ⟨479, true, (111223/1000000)⟩⟩, ⟨.polynomial 48, [59, 23, 50, 7, 56, 20, 19], ⟨358, true, (133517/1000000)⟩⟩, ⟨.polynomial 12, [56, 64, 67, 54, 29, 23, 42], ⟨168, true, (26069/200000)⟩⟩, ⟨.polynomial 13, [61, 0, 13, 55, 57, 49, 23], ⟨568, true, (140387/1000000)⟩⟩, ⟨.polynomial 14, [13, 6, 60], ⟨34, true, (69517/200000)⟩⟩, ⟨.polynomial 15, [5, 66, 4], ⟨49, true, (207131/500000)⟩⟩, ⟨.polynomial 44, [13, 65, 62], ⟨234, true, (285167/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (285167/1000000)⟩, ⟨49, true, (207131/500000)⟩, ⟨34, true, (69517/200000)⟩, ⟨568, true, (140387/1000000)⟩, ⟨168, true, (26069/200000)⟩, ⟨358, true, (133517/1000000)⟩, ⟨479, true, (111223/1000000)⟩, ⟨47, true, (210039/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [19, 44], ⟨357, true, (187803/1000000)⟩⟩, ⟨.polynomial 21, [1], ⟨123, true, (285167/1000000)⟩⟩, ⟨.polynomial 23, [19], ⟨134, false, (678333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 62, 72, 19, 13, 67, 15], ⟨146, true, (208923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 63, 73, 20, 11, 23, 28], ⟨467, true, (81133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [51, 64, 74, 21, 6, 23, 16], ⟨469, true, (193593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [51, 69, 72, 20, 38, 67, 23], ⟨156, true, (339581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 20, 70, 47, 44], ⟨169, false, (577239/1000000)⟩⟩]
def state24 : List Endpoint := [⟨169, false, (577239/1000000)⟩, ⟨156, true, (339581/1000000)⟩, ⟨469, true, (193593/1000000)⟩, ⟨467, true, (81133/500000)⟩, ⟨146, true, (208923/1000000)⟩, ⟨134, false, (678333/1000000)⟩, ⟨123, true, (285167/1000000)⟩, ⟨357, true, (187803/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [30, 3, 68, 71, 10, 31], ⟨36, true, (58959/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [31, 4, 69, 72, 9, 30], ⟨236, true, (99321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [32, 5, 70, 73, 7, 64], ⟨146, false, (426239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 63, 47, 10, 73, 67, 23], ⟨478, true, (52387/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [53, 16, 71, 25, 77, 29, 68], ⟨456, true, (129583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 65, 67, 33, 15, 86, 47], ⟨37, true, (330777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [52, 66, 68, 34, 58, 11], ⟨347, false, (267293/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [52, 64, 21, 69, 15, 13, 30], ⟨237, true, (287819/1000000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (287819/1000000)⟩, ⟨347, false, (267293/500000)⟩, ⟨37, true, (330777/1000000)⟩, ⟨456, true, (129583/1000000)⟩, ⟨478, true, (52387/500000)⟩, ⟨146, false, (426239/1000000)⟩, ⟨236, true, (99321/1000000)⟩, ⟨36, true, (58959/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 64, 65, 47, 33, 3, 71], ⟨457, true, (67867/500000)⟩⟩, ⟨.polynomial 41, [8, 26, 80], ⟨34, true, (347771/1000000)⟩⟩, ⟨.polynomial 0, [9, 87, 77], ⟨38, true, (151959/500000)⟩⟩, ⟨.polynomial 25, [5, 87, 76], ⟨39, true, (516777/1000000)⟩⟩, ⟨.polynomial 45, [10, 86, 83], ⟨234, true, (285321/1000000)⟩⟩, ⟨.polynomial 27, [84, 81, 16], ⟨347, true, (174133/500000)⟩⟩, ⟨.polynomial 28, [85, 80, 16], ⟨349, true, (379593/1000000)⟩⟩, ⟨.polynomial 29, [6, 77, 75], ⟨145, true, (160867/500000)⟩⟩]
def state26 : List Endpoint := [⟨145, true, (160867/500000)⟩, ⟨349, true, (379593/1000000)⟩, ⟨347, true, (174133/500000)⟩, ⟨234, true, (285321/1000000)⟩, ⟨39, true, (516777/1000000)⟩, ⟨38, true, (151959/500000)⟩, ⟨34, true, (347771/1000000)⟩, ⟨457, true, (67867/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨145, true, (160867/500000)⟩, ⟨349, true, (379593/1000000)⟩, ⟨347, true, (174133/500000)⟩, ⟨234, true, (285321/1000000)⟩, ⟨39, true, (516777/1000000)⟩, ⟨38, true, (151959/500000)⟩, ⟨34, true, (347771/1000000)⟩, ⟨457, true, (67867/500000)⟩, ⟨237, true, (287819/1000000)⟩, ⟨347, false, (267293/500000)⟩, ⟨37, true, (330777/1000000)⟩, ⟨478, true, (52387/500000)⟩, ⟨146, false, (426239/1000000)⟩, ⟨156, true, (339581/1000000)⟩, ⟨134, false, (678333/1000000)⟩, ⟨123, true, (285167/1000000)⟩, ⟨568, true, (140387/1000000)⟩, ⟨168, true, (26069/200000)⟩, ⟨358, true, (133517/1000000)⟩, ⟨58, true, (305421/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨125, true, (305591/1000000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 21, 22, 27, 28, 29, 32, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [6, 50, 10, 53, 9], ⟨36, true, (29511/250000)⟩⟩, ⟨.polynomial 31, [4, 26, 16, 2, 15], ⟨239, true, (60609/200000)⟩⟩, ⟨.polynomial 43, [5, 52, 10, 55, 11], ⟨236, true, (99707/1000000)⟩⟩, ⟨.polynomial 33, [57, 53, 56, 29, 12], ⟨136, true, (101187/1000000)⟩⟩, ⟨.polynomial 2, [58, 50, 56, 4, 38], ⟨148, true, (36991/250000)⟩⟩, ⟨.polynomial 47, [57, 50, 6, 51, 39], ⟨489, true, (93447/1000000)⟩⟩, ⟨.polynomial 34, [30, 6, 68, 60, 39], ⟨14, true, (119097/500000)⟩⟩, ⟨.polynomial 7, [12, 53, 26, 59, 39], ⟨48, true, (60243/500000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (60243/500000)⟩, ⟨14, true, (119097/500000)⟩, ⟨489, true, (93447/1000000)⟩, ⟨148, true, (36991/250000)⟩, ⟨136, true, (101187/1000000)⟩, ⟨236, true, (99707/1000000)⟩, ⟨239, true, (60609/200000)⟩, ⟨36, true, (29511/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [51, 12, 67, 9, 0, 56, 37], ⟨46, true, (68527/500000)⟩⟩, ⟨.polynomial 36, [72, 4, 27, 2, 14, 9, 23], ⟨58, true, (306569/1000000)⟩⟩, ⟨.polynomial 10, [73, 54, 72, 12, 34, 17, 43], ⟨47, true, (26283/125000)⟩⟩, ⟨.polynomial 37, [13, 52, 58, 11, 12, 53, 44], ⟨479, true, (55683/500000)⟩⟩, ⟨.polynomial 48, [67, 29, 58, 8, 64, 25, 24], ⟨358, true, (66969/500000)⟩⟩, ⟨.polynomial 12, [64, 72, 75, 62, 37, 29, 50], ⟨168, true, (13049/100000)⟩⟩, ⟨.polynomial 13, [69, 0, 14, 63, 65, 57, 28], ⟨568, true, (70243/500000)⟩⟩, ⟨.polynomial 14, [14, 6, 68], ⟨34, true, (174049/500000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (174049/500000)⟩, ⟨568, true, (70243/500000)⟩, ⟨168, true, (13049/100000)⟩, ⟨358, true, (66969/500000)⟩, ⟨479, true, (55683/500000)⟩, ⟨47, true, (26283/125000)⟩, ⟨58, true, (306569/1000000)⟩, ⟨46, true, (68527/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [5, 74, 4], ⟨49, true, (41463/100000)⟩⟩, ⟨.polynomial 44, [14, 73, 70], ⟨234, true, (285707/1000000)⟩⟩, ⟨.polynomial 20, [20, 52], ⟨357, true, (188149/1000000)⟩⟩, ⟨.polynomial 21, [1], ⟨123, true, (285707/1000000)⟩⟩, ⟨.polynomial 23, [20], ⟨134, false, (339133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 70, 80, 20, 14, 75, 16], ⟨146, true, (41787/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 71, 81, 21, 11, 24, 33], ⟨467, true, (162463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [59, 72, 82, 22, 6, 24, 17], ⟨469, true, (48461/250000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (48461/250000)⟩, ⟨467, true, (162463/1000000)⟩, ⟨146, true, (41787/200000)⟩, ⟨134, false, (339133/500000)⟩, ⟨123, true, (285707/1000000)⟩, ⟨357, true, (188149/1000000)⟩, ⟨234, true, (285707/1000000)⟩, ⟨49, true, (41463/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 77, 80, 21, 46, 75, 24], ⟨156, true, (67921/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 21, 78, 55, 52], ⟨169, false, (28861/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [35, 3, 76, 79, 10, 36], ⟨36, true, (118101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [36, 4, 77, 80, 9, 35], ⟨236, true, (49887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [37, 5, 78, 81, 7, 72], ⟨146, false, (426097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 71, 55, 10, 81, 75, 24], ⟨478, true, (52399/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [61, 16, 79, 26, 85, 30, 76], ⟨456, true, (64799/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 73, 75, 38, 15, 94, 55], ⟨37, true, (16543/50000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (16543/50000)⟩, ⟨456, true, (64799/500000)⟩, ⟨478, true, (52399/500000)⟩, ⟨146, false, (426097/1000000)⟩, ⟨236, true, (49887/500000)⟩, ⟨36, true, (118101/1000000)⟩, ⟨169, false, (28861/50000)⟩, ⟨156, true, (67921/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (16543/50000)⟩, ⟨456, true, (64799/500000)⟩, ⟨478, true, (52399/500000)⟩, ⟨146, false, (426097/1000000)⟩, ⟨236, true, (49887/500000)⟩, ⟨36, true, (118101/1000000)⟩, ⟨169, false, (28861/50000)⟩, ⟨156, true, (67921/200000)⟩, ⟨469, true, (48461/250000)⟩, ⟨467, true, (162463/1000000)⟩, ⟨134, false, (339133/500000)⟩, ⟨123, true, (285707/1000000)⟩, ⟨234, true, (285707/1000000)⟩, ⟨568, true, (70243/500000)⟩, ⟨168, true, (13049/100000)⟩, ⟨358, true, (66969/500000)⟩, ⟨479, true, (55683/500000)⟩, ⟨58, true, (306569/1000000)⟩, ⟨46, true, (68527/500000)⟩, ⟨239, true, (60609/200000)⟩, ⟨145, true, (160867/500000)⟩, ⟨457, true, (67867/500000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20, 22, 23, 30, 32, 39, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [29, 42, 44, 21, 35, 10], ⟨347, false, (534541/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [29, 40, 17, 45, 13, 12, 20], ⟨237, true, (9017/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 40, 41, 25, 22, 3, 47], ⟨457, true, (135749/1000000)⟩⟩, ⟨.polynomial 41, [8, 21, 56], ⟨34, true, (69631/200000)⟩⟩, ⟨.polynomial 0, [9, 63, 53], ⟨38, true, (304101/1000000)⟩⟩, ⟨.polynomial 25, [5, 63, 52], ⟨39, true, (25843/50000)⟩⟩, ⟨.polynomial 45, [10, 62, 59], ⟨234, true, (142887/500000)⟩⟩, ⟨.polynomial 27, [60, 57, 16], ⟨347, true, (348463/1000000)⟩⟩]
def state31 : List Endpoint := [⟨347, true, (348463/1000000)⟩, ⟨234, true, (142887/500000)⟩, ⟨39, true, (25843/50000)⟩, ⟨38, true, (304101/1000000)⟩, ⟨34, true, (69631/200000)⟩, ⟨457, true, (135749/1000000)⟩, ⟨237, true, (9017/31250)⟩, ⟨347, false, (534541/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [61, 56, 16], ⟨349, true, (94961/250000)⟩⟩, ⟨.polynomial 29, [6, 53, 51], ⟨145, true, (321749/1000000)⟩⟩, ⟨.polynomial 42, [6, 60, 10, 63, 9], ⟨36, true, (23627/200000)⟩⟩, ⟨.polynomial 31, [4, 37, 22, 2, 21], ⟨239, true, (30371/100000)⟩⟩, ⟨.polynomial 43, [5, 62, 10, 65, 11], ⟨236, true, (1249/12500)⟩⟩, ⟨.polynomial 33, [67, 63, 66, 40, 12], ⟨136, true, (25299/250000)⟩⟩, ⟨.polynomial 2, [68, 60, 66, 4, 49], ⟨148, true, (147967/1000000)⟩⟩, ⟨.polynomial 47, [67, 60, 6, 61, 50], ⟨489, true, (93497/1000000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (93497/1000000)⟩, ⟨148, true, (147967/1000000)⟩, ⟨136, true, (25299/250000)⟩, ⟨236, true, (1249/12500)⟩, ⟨239, true, (30371/100000)⟩, ⟨36, true, (23627/200000)⟩, ⟨145, true, (321749/1000000)⟩, ⟨349, true, (94961/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [41, 6, 78, 70, 50], ⟨14, true, (238199/1000000)⟩⟩, ⟨.polynomial 7, [12, 63, 34, 69, 50], ⟨48, true, (483/4000)⟩⟩, ⟨.polynomial 35, [61, 12, 77, 9, 0, 66, 48], ⟨46, true, (27427/200000)⟩⟩, ⟨.polynomial 36, [82, 4, 34, 2, 14, 9, 29], ⟨58, true, (76711/250000)⟩⟩, ⟨.polynomial 10, [83, 64, 82, 12, 45, 17, 54], ⟨47, true, (210331/1000000)⟩⟩, ⟨.polynomial 37, [13, 62, 68, 11, 12, 63, 55], ⟨479, true, (22283/200000)⟩⟩, ⟨.polynomial 48, [77, 36, 68, 8, 74, 29, 25], ⟨358, true, (8377/62500)⟩⟩, ⟨.polynomial 12, [74, 82, 85, 72, 48, 36, 60], ⟨168, true, (65261/500000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (65261/500000)⟩, ⟨358, true, (8377/62500)⟩, ⟨479, true, (22283/200000)⟩, ⟨47, true, (210331/1000000)⟩, ⟨58, true, (76711/250000)⟩, ⟨46, true, (27427/200000)⟩, ⟨48, true, (483/4000)⟩, ⟨14, true, (238199/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [79, 0, 14, 73, 75, 67, 34], ⟨568, true, (35127/250000)⟩⟩, ⟨.polynomial 14, [14, 6, 78], ⟨34, true, (34827/100000)⟩⟩, ⟨.polynomial 15, [5, 84, 4], ⟨49, true, (207373/500000)⟩⟩, ⟨.polynomial 44, [14, 83, 80], ⟨234, true, (1787/6250)⟩⟩, ⟨.polynomial 20, [20, 63], ⟨357, true, (37651/200000)⟩⟩, ⟨.polynomial 21, [1], ⟨123, true, (1787/6250)⟩⟩, ⟨.polynomial 23, [20], ⟨134, false, (678251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 80, 90, 20, 14, 85, 16], ⟨146, true, (104469/500000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (104469/500000)⟩, ⟨134, false, (678251/1000000)⟩, ⟨123, true, (1787/6250)⟩, ⟨357, true, (37651/200000)⟩, ⟨234, true, (1787/6250)⟩, ⟨49, true, (207373/500000)⟩, ⟨34, true, (34827/100000)⟩, ⟨568, true, (35127/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [68, 81, 91, 21, 11, 24, 34], ⟨467, true, (162523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [69, 82, 92, 22, 6, 24, 17], ⟨469, true, (96969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [3, 2, 20, 87, 65, 62], ⟨169, false, (9019/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [34, 2, 85, 88, 9, 35], ⟨36, true, (23631/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [35, 3, 86, 89, 8, 34], ⟨236, true, (19989/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [71, 79, 64, 8, 89, 83, 22], ⟨478, true, (20961/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [70, 14, 87, 24, 93, 28, 84], ⟨456, true, (129601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 81, 83, 36, 13, 102, 64], ⟨37, true, (41361/125000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (41361/125000)⟩, ⟨456, true, (129601/1000000)⟩, ⟨478, true, (20961/200000)⟩, ⟨236, true, (19989/200000)⟩, ⟨36, true, (23631/200000)⟩, ⟨169, false, (9019/15625)⟩, ⟨469, true, (96969/500000)⟩, ⟨467, true, (162523/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (41361/125000)⟩, ⟨456, true, (129601/1000000)⟩, ⟨478, true, (20961/200000)⟩, ⟨236, true, (19989/200000)⟩, ⟨36, true, (23631/200000)⟩, ⟨169, false, (9019/15625)⟩, ⟨469, true, (96969/500000)⟩, ⟨467, true, (162523/1000000)⟩, ⟨134, false, (678251/1000000)⟩, ⟨123, true, (1787/6250)⟩, ⟨234, true, (1787/6250)⟩, ⟨568, true, (35127/250000)⟩, ⟨358, true, (8377/62500)⟩, ⟨479, true, (22283/200000)⟩, ⟨58, true, (76711/250000)⟩, ⟨46, true, (27427/200000)⟩, ⟨239, true, (30371/100000)⟩, ⟨145, true, (321749/1000000)⟩, ⟨457, true, (135749/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 15, 17, 18, 20, 21, 28, 30, 37, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 39, 41, 18, 32, 8], ⟨347, false, (534531/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [26, 37, 14, 42, 11, 10, 17], ⟨237, true, (288831/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 37, 38, 22, 19, 3, 44], ⟨457, true, (16969/125000)⟩⟩, ⟨.polynomial 41, [7, 18, 53], ⟨34, true, (34829/100000)⟩⟩, ⟨.polynomial 0, [8, 60, 50], ⟨38, true, (60831/200000)⟩⟩, ⟨.polynomial 25, [5, 60, 49], ⟨39, true, (64611/125000)⟩⟩, ⟨.polynomial 45, [9, 59, 56], ⟨234, true, (57189/200000)⟩⟩, ⟨.polynomial 27, [57, 54, 14], ⟨347, true, (348523/1000000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (348523/1000000)⟩, ⟨234, true, (57189/200000)⟩, ⟨39, true, (64611/125000)⟩, ⟨38, true, (60831/200000)⟩, ⟨34, true, (34829/100000)⟩, ⟨457, true, (16969/125000)⟩, ⟨237, true, (288831/1000000)⟩, ⟨347, false, (534531/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [58, 53, 14], ⟨349, true, (189969/500000)⟩⟩, ⟨.polynomial 29, [6, 50, 48], ⟨145, true, (40219/125000)⟩⟩, ⟨.polynomial 42, [6, 57, 10, 60, 9], ⟨36, true, (59083/500000)⟩⟩, ⟨.polynomial 31, [4, 34, 20, 2, 19], ⟨239, true, (151981/500000)⟩⟩, ⟨.polynomial 43, [5, 59, 10, 62, 11], ⟨236, true, (100001/1000000)⟩⟩, ⟨.polynomial 33, [64, 60, 63, 37, 12], ⟨136, true, (50599/500000)⟩⟩, ⟨.polynomial 2, [65, 57, 63, 4, 46], ⟨148, true, (2312/15625)⟩⟩, ⟨.polynomial 47, [64, 57, 6, 58, 47], ⟨489, true, (18703/200000)⟩⟩]
def state37 : List Endpoint := [⟨489, true, (18703/200000)⟩, ⟨148, true, (2312/15625)⟩, ⟨136, true, (50599/500000)⟩, ⟨236, true, (100001/1000000)⟩, ⟨239, true, (151981/500000)⟩, ⟨36, true, (59083/500000)⟩, ⟨145, true, (40219/125000)⟩, ⟨349, true, (189969/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [38, 6, 75, 67, 47], ⟨14, true, (1191/5000)⟩⟩, ⟨.polynomial 7, [12, 60, 31, 66, 47], ⟨48, true, (24163/200000)⟩⟩, ⟨.polynomial 35, [58, 12, 74, 9, 0, 63, 45], ⟨46, true, (3429/25000)⟩⟩, ⟨.polynomial 36, [79, 4, 31, 2, 14, 9, 27], ⟨58, true, (306911/1000000)⟩⟩, ⟨.polynomial 10, [80, 61, 79, 12, 42, 17, 51], ⟨47, true, (210351/1000000)⟩⟩, ⟨.polynomial 37, [13, 59, 65, 11, 12, 60, 52], ⟨479, true, (13929/125000)⟩⟩, ⟨.polynomial 12, [70, 78, 81, 68, 44, 33, 56], ⟨168, true, (130529/1000000)⟩⟩, ⟨.polynomial 14, [12, 4, 73], ⟨34, true, (174163/500000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (174163/500000)⟩, ⟨168, true, (130529/1000000)⟩, ⟨479, true, (13929/125000)⟩, ⟨47, true, (210351/1000000)⟩, ⟨58, true, (306911/1000000)⟩, ⟨46, true, (3429/25000)⟩, ⟨48, true, (24163/200000)⟩, ⟨14, true, (1191/5000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 15, [3, 79, 2], ⟨49, true, (414783/1000000)⟩⟩, ⟨.polynomial 44, [12, 78, 75], ⟨234, true, (286001/1000000)⟩⟩, ⟨.polynomial 20, [18, 58], ⟨357, true, (188287/1000000)⟩⟩, ⟨.polynomial 21, [1], ⟨123, true, (286001/1000000)⟩⟩, ⟨.polynomial 23, [18], ⟨134, false, (84781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 75, 85, 18, 12, 80, 14], ⟨146, true, (208939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 76, 86, 19, 9, 22, 32], ⟨467, true, (162541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [64, 77, 87, 20, 6, 22, 15], ⟨469, true, (193971/1000000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (193971/1000000)⟩, ⟨467, true, (162541/1000000)⟩, ⟨146, true, (208939/1000000)⟩, ⟨134, false, (84781/125000)⟩, ⟨123, true, (286001/1000000)⟩, ⟨357, true, (188287/1000000)⟩, ⟨234, true, (286001/1000000)⟩, ⟨49, true, (414783/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨469, true, (193971/1000000)⟩, ⟨467, true, (162541/1000000)⟩, ⟨146, true, (208939/1000000)⟩, ⟨134, false, (84781/125000)⟩, ⟨123, true, (286001/1000000)⟩, ⟨357, true, (188287/1000000)⟩, ⟨234, true, (286001/1000000)⟩, ⟨34, true, (174163/500000)⟩, ⟨168, true, (130529/1000000)⟩, ⟨479, true, (13929/125000)⟩, ⟨58, true, (306911/1000000)⟩, ⟨46, true, (3429/25000)⟩, ⟨148, true, (2312/15625)⟩, ⟨136, true, (50599/500000)⟩, ⟨239, true, (151981/500000)⟩, ⟨145, true, (40219/125000)⟩, ⟨457, true, (16969/125000)⟩, ⟨237, true, (288831/1000000)⟩, ⟨347, false, (534531/1000000)⟩, ⟨37, true, (41361/125000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 17, 18, 20, 22, 29, 30, 31, 32, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [3, 2, 13, 49, 29, 26], ⟨169, false, (115443/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [19, 2, 48, 50, 8, 20], ⟨36, true, (29543/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [20, 3, 49, 51, 8, 19], ⟨236, true, (100011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 42, 28, 8, 51, 46, 15], ⟨478, true, (13101/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [34, 12, 50, 17, 54, 19, 47], ⟨456, true, (64801/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 44, 46, 21, 12, 63, 28], ⟨37, true, (330897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 45, 47, 22, 39, 9], ⟨347, false, (534529/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [33, 43, 16, 48, 13, 11, 21], ⟨237, true, (14447/50000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (14447/50000)⟩, ⟨347, false, (534529/1000000)⟩, ⟨37, true, (330897/1000000)⟩, ⟨456, true, (64801/500000)⟩, ⟨478, true, (13101/125000)⟩, ⟨236, true, (100011/1000000)⟩, ⟨36, true, (29543/250000)⟩, ⟨169, false, (115443/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 43, 44, 29, 23, 3, 50], ⟨457, true, (135753/1000000)⟩⟩, ⟨.polynomial 41, [7, 20, 58], ⟨34, true, (87083/250000)⟩⟩, ⟨.polynomial 0, [8, 64, 56], ⟨38, true, (76043/250000)⟩⟩, ⟨.polynomial 25, [5, 64, 55], ⟨39, true, (516897/1000000)⟩⟩, ⟨.polynomial 45, [9, 63, 61], ⟨234, true, (286011/1000000)⟩⟩, ⟨.polynomial 27, [62, 60, 14], ⟨347, true, (348541/1000000)⟩⟩, ⟨.polynomial 28, [63, 59, 14], ⟨349, true, (379971/1000000)⟩⟩, ⟨.polynomial 29, [6, 56, 54], ⟨145, true, (321753/1000000)⟩⟩]
def state41 : List Endpoint := [⟨145, true, (321753/1000000)⟩, ⟨349, true, (379971/1000000)⟩, ⟨347, true, (348541/1000000)⟩, ⟨234, true, (286011/1000000)⟩, ⟨39, true, (516897/1000000)⟩, ⟨38, true, (76043/250000)⟩, ⟨34, true, (87083/250000)⟩, ⟨457, true, (135753/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [6, 63, 10, 65, 9], ⟨36, true, (4727/40000)⟩⟩, ⟨.polynomial 31, [4, 41, 21, 2, 20], ⟨239, true, (38007/125000)⟩⟩, ⟨.polynomial 43, [5, 65, 10, 67, 11], ⟨236, true, (1563/15625)⟩⟩, ⟨.polynomial 47, [67, 61, 4, 62, 52], ⟨489, true, (46761/500000)⟩⟩, ⟨.polynomial 7, [9, 63, 30, 68, 51], ⟨48, true, (120831/1000000)⟩⟩, ⟨.polynomial 35, [61, 9, 75, 6, 0, 66, 49], ⟨46, true, (8573/62500)⟩⟩, ⟨.polynomial 10, [80, 63, 79, 8, 45, 13, 54], ⟨47, true, (210357/1000000)⟩⟩, ⟨.polynomial 37, [9, 61, 67, 7, 8, 62, 55], ⟨479, true, (111437/1000000)⟩⟩]
def state42 : List Endpoint := [⟨479, true, (111437/1000000)⟩, ⟨47, true, (210357/1000000)⟩, ⟨46, true, (8573/62500)⟩, ⟨48, true, (120831/1000000)⟩, ⟨489, true, (46761/500000)⟩, ⟨236, true, (1563/15625)⟩, ⟨239, true, (38007/125000)⟩, ⟨36, true, (4727/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨479, true, (111437/1000000)⟩, ⟨47, true, (210357/1000000)⟩, ⟨46, true, (8573/62500)⟩, ⟨489, true, (46761/500000)⟩, ⟨236, true, (1563/15625)⟩, ⟨239, true, (38007/125000)⟩, ⟨36, true, (4727/40000)⟩, ⟨145, true, (321753/1000000)⟩, ⟨349, true, (379971/1000000)⟩, ⟨347, true, (348541/1000000)⟩, ⟨457, true, (135753/1000000)⟩, ⟨237, true, (14447/50000)⟩, ⟨347, false, (534529/1000000)⟩, ⟨37, true, (330897/1000000)⟩, ⟨478, true, (13101/125000)⟩, ⟨146, true, (208939/1000000)⟩, ⟨169, true, (58299/200000)⟩, ⟨167, true, (21099/200000)⟩, ⟨16, true, (35259/200000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (341083/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (261241060287/605000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 20, 26, 44, 45, 46, 47, 48, 50, 51, 56, 57, 58, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 14, [6, 2, 37], ⟨34, true, (348343/1000000)⟩⟩, ⟨.polynomial 15, [2, 41, 1], ⟨49, true, (207397/500000)⟩⟩, ⟨.polynomial 44, [6, 40, 39], ⟨234, true, (17877/62500)⟩⟩, ⟨.polynomial 21, [0], ⟨123, true, (17877/62500)⟩⟩, ⟨.polynomial 23, [11], ⟨134, false, (678247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [30, 39, 46, 11, 6, 14, 19], ⟨467, true, (162547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [31, 40, 47, 12, 4, 14, 9], ⟨469, true, (193983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [19, 1, 42, 44, 6, 20], ⟨36, true, (118177/1000000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (118177/1000000)⟩, ⟨469, true, (193983/1000000)⟩, ⟨467, true, (162547/1000000)⟩, ⟨134, false, (678247/1000000)⟩, ⟨123, true, (17877/62500)⟩, ⟨234, true, (17877/62500)⟩, ⟨49, true, (207397/500000)⟩, ⟨34, true, (348343/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [20, 2, 43, 45, 5, 19], ⟨236, true, (25009/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 38, 40, 19, 8, 54, 28], ⟨37, true, (3309/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [32, 39, 41, 20, 34, 5], ⟨347, false, (8352/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [32, 37, 11, 42, 8, 7, 16], ⟨237, true, (144491/500000)⟩⟩, ⟨.polynomial 41, [4, 14, 49], ⟨34, true, (69669/200000)⟩⟩, ⟨.polynomial 45, [4, 51, 50], ⟨234, true, (71509/250000)⟩⟩, ⟨.polynomial 27, [51, 49, 8], ⟨347, true, (348547/1000000)⟩⟩, ⟨.polynomial 28, [52, 48, 8], ⟨349, true, (379983/1000000)⟩⟩]
def state44 : List Endpoint := [⟨349, true, (379983/1000000)⟩, ⟨347, true, (348547/1000000)⟩, ⟨234, true, (71509/250000)⟩, ⟨34, true, (69669/200000)⟩, ⟨237, true, (144491/500000)⟩, ⟨347, false, (8352/15625)⟩, ⟨37, true, (3309/10000)⟩, ⟨236, true, (25009/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 42, [3, 51, 6, 53, 5], ⟨36, true, (59089/500000)⟩⟩, ⟨.polynomial 31, [3, 37, 13, 1, 12], ⟨239, true, (304091/1000000)⟩⟩, ⟨.polynomial 43, [4, 53, 6, 55, 7], ⟨236, true, (25011/250000)⟩⟩, ⟨.polynomial 10, [64, 50, 63, 4, 38, 29, 42], ⟨47, true, (210359/1000000)⟩⟩, ⟨.polynomial 37, [5, 48, 52, 27, 4, 49, 43], ⟨479, true, (111439/1000000)⟩⟩, ⟨.polynomial 49, [7, 38, 60, 56, 17, 15, 16], ⟨267, true, (21531/125000)⟩⟩, ⟨.polynomial 50, [8, 38, 61, 55, 18, 15, 17], ⟨269, true, (131973/500000)⟩⟩, ⟨.polynomial 39, [6, 64, 57], ⟨38, true, (152089/500000)⟩⟩]
def state45 : List Endpoint := [⟨38, true, (152089/500000)⟩, ⟨269, true, (131973/500000)⟩, ⟨267, true, (21531/125000)⟩, ⟨479, true, (111439/1000000)⟩, ⟨47, true, (210359/1000000)⟩, ⟨236, true, (25011/250000)⟩, ⟨239, true, (304091/1000000)⟩, ⟨36, true, (59089/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨38, true, (152089/500000)⟩, ⟨269, true, (131973/500000)⟩, ⟨267, true, (21531/125000)⟩, ⟨479, true, (111439/1000000)⟩, ⟨47, true, (210359/1000000)⟩, ⟨236, true, (25011/250000)⟩, ⟨239, true, (304091/1000000)⟩, ⟨36, true, (59089/500000)⟩, ⟨347, true, (348547/1000000)⟩, ⟨237, true, (144491/500000)⟩, ⟨347, false, (8352/15625)⟩, ⟨134, false, (678247/1000000)⟩, ⟨478, true, (13101/125000)⟩, ⟨146, true, (208939/1000000)⟩, ⟨16, true, (35259/200000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 19, 38, 39, 42, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 70, 71] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [5, 29, 28], ⟨234, true, (71511/250000)⟩⟩, ⟨.polynomial 51, [23, 4, 18], ⟨149, true, (297439/1000000)⟩⟩, ⟨.polynomial 21, [1], ⟨123, true, (71511/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [19, 28, 34, 10, 7, 11, 15], ⟨467, true, (40637/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [14, 0, 30, 32, 3, 13], ⟨236, true, (50023/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [20, 22, 8, 27, 4, 2, 11], ⟨237, true, (288997/1000000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (288997/1000000)⟩, ⟨236, true, (50023/500000)⟩, ⟨467, true, (40637/250000)⟩, ⟨123, true, (71511/250000)⟩, ⟨149, true, (297439/1000000)⟩, ⟨234, true, (71511/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-152089/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-71511/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-297439/1000000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-50023/500000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-35259/200000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-288997/1000000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-21531/125000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-208939/1000000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-131973/500000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((678247/1000000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (152089/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((152089/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (71511/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((71511/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (297439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((297439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (50023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((50023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (35259/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((35259/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (288997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((288997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (21531/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((21531/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (208939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((208939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (131973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((131973/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (678247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((678247/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12769/100000),(227023/500000)), ((24987/200000),(406057/1000000)), ((539161/1000000),(851687/1000000)), ((271113/500000),(79887/100000)), ((539161/1000000),(851687/1000000)), ((271113/500000),(34883/40000)), ((448661/1000000),(832451/1000000)), ((27473/200000),(6259/12500)), ((178699/1000000),(110263/200000)), ((632161/1000000),(853009/1000000)), ((750319/1000000),1), ((171821/1000000),(31657/55000)), ((24987/200000),(536007/1000000)), ((4183/5000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(8596/15625)), ((529671/1000000),(870807/1000000)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((234127/1000000),(220/251)), ((33469/250000),(719071/1000000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((719829/1000000),1), ((156641/1000000),(31657/55000)), ((31/251),(558181/1000000)), ((145909/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(156641/1000000)⟩, ⟨1,12,false,(558181/1000000)⟩, ⟨2,1,false,(8596/15625)⟩, ⟨3,2,false,(870807/1000000)⟩, ⟨3,10,true,(719829/1000000)⟩, ⟨4,13,true,(145909/200000)⟩, ⟨5,7,true,(33469/250000)⟩, ⟨6,6,true,(234127/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(16909/31250)), ((529671/1000000),(870807/1000000)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((387451/1000000),(220/251)), ((33469/250000),(68097/125000)), ((40619/250000),(38383/62500)), ((261781/500000),(220/251)), ((719829/1000000),1), ((156641/1000000),(31657/55000)), ((31/251),(558181/1000000)), ((145909/200000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(16909/31250)⟩, ⟨8,6,true,(74141/250000)⟩, ⟨9,7,false,(166889/250000)⟩, ⟨10,7,false,(68097/125000)⟩, ⟨11,8,true,(40619/250000)⟩, ⟨12,6,true,(181743/500000)⟩, ⟨13,6,true,(387451/1000000)⟩, ⟨14,8,false,(38383/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124447/1000000),(470329/1000000)), ((123817/1000000),(16909/31250)), ((529671/1000000),(870807/1000000)), ((53071/125000),(870807/1000000)), ((529671/1000000),(870807/1000000)), ((441819/1000000),(875553/1000000)), ((387451/1000000),(220/251)), ((33469/250000),(68097/125000)), ((40619/250000),(38383/62500)), ((261781/500000),(220/251)), ((719829/1000000),1), ((156641/1000000),(31657/55000)), ((123817/1000000),(558181/1000000)), ((145909/200000),1)]
def cutGroup2 : List Cut := [⟨15,4,false,(870807/1000000)⟩, ⟨16,0,true,(124447/1000000)⟩, ⟨17,3,false,(875553/1000000)⟩, ⟨18,5,false,(875553/1000000)⟩, ⟨19,12,true,(123817/1000000)⟩, ⟨20,1,true,(123817/1000000)⟩, ⟨21,3,false,(870807/1000000)⟩, ⟨22,3,true,(53071/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124499/1000000),(116673/250000)), ((123817/1000000),(115287/250000)), ((530417/1000000),(870807/1000000)), ((267773/500000),(870807/1000000)), ((530417/1000000),(870807/1000000)), ((267773/500000),(875553/1000000)), ((387451/1000000),(220/251)), ((33469/250000),(68097/125000)), ((40619/250000),(589859/1000000)), ((261781/500000),(220/251)), ((719829/1000000),1), ((156641/1000000),(31657/55000)), ((123817/1000000),(558181/1000000)), ((145909/200000),1)]
def cutGroup3 : List Cut := [⟨23,0,false,(116673/250000)⟩, ⟨23,4,true,(530417/1000000)⟩, ⟨24,1,false,(115287/250000)⟩, ⟨24,3,true,(267773/500000)⟩, ⟨25,8,false,(589859/1000000)⟩, ⟨26,5,true,(267773/500000)⟩, ⟨27,2,true,(530417/1000000)⟩, ⟨28,0,true,(124499/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124499/1000000),(116673/250000)), ((123817/1000000),(115287/250000)), ((530417/1000000),(217277/250000)), ((267773/500000),(402291/500000)), ((530417/1000000),(870807/1000000)), ((267773/500000),(875501/1000000)), ((387451/1000000),(220/251)), ((134237/1000000),(68097/125000)), ((40619/250000),(589859/1000000)), ((261781/500000),(220/251)), ((723657/1000000),1), ((80151/500000),(31657/55000)), ((123817/1000000),(552133/1000000)), ((166597/200000),1)]
def cutGroup4 : List Cut := [⟨0,11,true,(80151/500000)⟩, ⟨1,12,false,(552133/1000000)⟩, ⟨3,2,false,(217277/250000)⟩, ⟨3,10,true,(723657/1000000)⟩, ⟨29,3,false,(402291/500000)⟩, ⟨4,13,true,(166597/200000)⟩, ⟨30,5,false,(875501/1000000)⟩, ⟨5,7,true,(134237/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124499/1000000),(116673/250000)), ((123817/1000000),(115287/250000)), ((530417/1000000),(217277/250000)), ((267773/500000),(402291/500000)), ((530417/1000000),(870807/1000000)), ((267773/500000),(875501/1000000)), ((387763/1000000),(421073/500000)), ((134237/1000000),(520927/1000000)), ((177509/1000000),(923/1600)), ((314273/500000),(875501/1000000)), ((723657/1000000),1), ((80151/500000),(31657/55000)), ((123817/1000000),(552133/1000000)), ((166597/200000),1)]
def cutGroup5 : List Cut := [⟨31,6,false,(855653/1000000)⟩, ⟨32,6,false,(421073/500000)⟩, ⟨33,9,false,(875501/1000000)⟩, ⟨34,9,true,(314273/500000)⟩, ⟨10,7,false,(520927/1000000)⟩, ⟨11,8,true,(177509/1000000)⟩, ⟨13,6,true,(387763/1000000)⟩, ⟨14,8,false,(923/1600)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124783/1000000),(116673/250000)), ((31077/250000),(115287/250000)), ((530417/1000000),(855653/1000000)), ((267773/500000),(402291/500000)), ((530417/1000000),(855653/1000000)), ((267773/500000),(872923/1000000)), ((193893/500000),(421073/500000)), ((134237/1000000),(520927/1000000)), ((177509/1000000),(923/1600)), ((314273/500000),(875501/1000000)), ((723657/1000000),1), ((80151/500000),(31657/55000)), ((31077/250000),(552133/1000000)), ((166597/200000),1)]
def cutGroup6 : List Cut := [⟨35,6,true,(193893/500000)⟩, ⟨15,4,false,(217277/250000)⟩, ⟨16,0,true,(124783/1000000)⟩, ⟨36,2,false,(855653/1000000)⟩, ⟨37,4,false,(855653/1000000)⟩, ⟨18,5,false,(872923/1000000)⟩, ⟨19,12,true,(31077/250000)⟩, ⟨20,1,true,(31077/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124783/1000000),(228397/500000)), ((31077/250000),(103297/250000)), ((267773/500000),(855653/1000000)), ((539161/1000000),(402291/500000)), ((267773/500000),(855653/1000000)), ((539161/1000000),(872923/1000000)), ((216479/500000),(421073/500000)), ((134237/1000000),(520927/1000000)), ((177509/1000000),(141633/250000)), ((314273/500000),(875501/1000000)), ((723657/1000000),1), ((80151/500000),(31657/55000)), ((31077/250000),(552133/1000000)), ((166597/200000),1)]
def cutGroup7 : List Cut := [⟨21,4,true,(267773/500000)⟩, ⟨23,0,false,(228397/500000)⟩, ⟨24,1,false,(103297/250000)⟩, ⟨24,3,true,(539161/1000000)⟩, ⟨38,6,true,(216479/500000)⟩, ⟨25,8,false,(141633/250000)⟩, ⟨26,5,true,(539161/1000000)⟩, ⟨27,2,true,(267773/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63581/500000),(228397/500000)), ((3897/31250),(103297/250000)), ((267773/500000),(426513/500000)), ((539161/1000000),(79887/100000)), ((267773/500000),(855653/1000000)), ((539161/1000000),(872923/1000000)), ((216479/500000),(421073/500000)), ((134237/1000000),(520927/1000000)), ((177509/1000000),(141633/250000)), ((314273/500000),(875501/1000000)), ((750319/1000000),1), ((171821/1000000),(31657/55000)), ((3897/31250),(536007/1000000)), ((166597/200000),1)]
def cutGroup8 : List Cut := [⟨28,0,true,(63581/500000)⟩, ⟨39,1,true,(3897/31250)⟩, ⟨0,11,true,(171821/1000000)⟩, ⟨1,12,false,(536007/1000000)⟩, ⟨40,12,true,(3897/31250)⟩, ⟨3,2,false,(426513/500000)⟩, ⟨3,10,true,(750319/1000000)⟩, ⟨29,3,false,(79887/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63581/500000),(228397/500000)), ((3897/31250),(103297/250000)), ((267773/500000),(426513/500000)), ((539161/1000000),(79887/100000)), ((267773/500000),(855653/1000000)), ((539161/1000000),(872769/1000000)), ((216479/500000),(832451/1000000)), ((27473/200000),(6259/12500)), ((177509/1000000),(141633/250000)), ((632161/1000000),(853009/1000000)), ((750319/1000000),1), ((171821/1000000),(31657/55000)), ((3897/31250),(536007/1000000)), ((4183/5000),1)]
def cutGroup9 : List Cut := [⟨4,13,true,(4183/5000)⟩, ⟨30,5,false,(872769/1000000)⟩, ⟨5,7,true,(27473/200000)⟩, ⟨32,6,false,(832451/1000000)⟩, ⟨33,9,false,(872769/1000000)⟩, ⟨41,9,false,(853009/1000000)⟩, ⟨34,9,true,(632161/1000000)⟩, ⟨10,7,false,(6259/12500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((12769/100000),(228397/500000)), ((3897/31250),(103297/250000)), ((267773/500000),(851687/1000000)), ((539161/1000000),(79887/100000)), ((267773/500000),(851687/1000000)), ((539161/1000000),(34883/40000)), ((216479/500000),(832451/1000000)), ((27473/200000),(6259/12500)), ((178699/1000000),(559619/1000000)), ((632161/1000000),(853009/1000000)), ((750319/1000000),1), ((171821/1000000),(31657/55000)), ((24987/200000),(536007/1000000)), ((4183/5000),1)]
def cutGroup10 : List Cut := [⟨11,8,true,(178699/1000000)⟩, ⟨14,8,false,(559619/1000000)⟩, ⟨15,4,false,(426513/500000)⟩, ⟨16,0,true,(12769/100000)⟩, ⟨36,2,false,(851687/1000000)⟩, ⟨37,4,false,(851687/1000000)⟩, ⟨18,5,false,(34883/40000)⟩, ⟨19,12,true,(24987/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((12769/100000),(227023/500000)), ((24987/200000),(406057/1000000)), ((267773/500000),(851687/1000000)), ((271113/500000),(79887/100000)), ((539161/1000000),(851687/1000000)), ((271113/500000),(34883/40000)), ((448661/1000000),(832451/1000000)), ((27473/200000),(6259/12500)), ((178699/1000000),(110263/200000)), ((632161/1000000),(853009/1000000)), ((750319/1000000),1), ((171821/1000000),(31657/55000)), ((24987/200000),(536007/1000000)), ((4183/5000),1)]
def cutGroup11 : List Cut := [⟨20,1,true,(24987/200000)⟩, ⟨21,4,true,(539161/1000000)⟩, ⟨23,0,false,(227023/500000)⟩, ⟨24,1,false,(406057/1000000)⟩, ⟨24,3,true,(271113/500000)⟩, ⟨38,6,true,(448661/1000000)⟩, ⟨25,8,false,(110263/200000)⟩, ⟨26,5,true,(271113/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨27,2,true,(539161/1000000)⟩]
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((66000358441/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-177170227669/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((299791089/25000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1181135783/10000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-29320961597/440000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-42511954973/200000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-78879016309/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-58420171327/1000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((9195643/312500000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-737116305401/5500000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((6077/500000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2143142587/31250000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5243159503/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (228887/500000)⟩, ⟨148, false, (129065379521/200000000000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨125, false, (3178719129/4000000000)⟩, ⟨247, false, (717286081921/1000000000000)⟩, ⟨234, false, (1814313657/3125000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨14, false, (148877/200000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨34, false, (93466014761/125000000000)⟩, ⟨25, false, (30419675949/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨349, true, (7381213987/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨125, true, (87384776769/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (271113/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (31533985239/125000000000)⟩, ⟨37, true, (177170227669/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨34, true, (43898955537/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4487001379/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (228887/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((228887/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (129065379521/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((129065379521/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (339186973641/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((339186973641/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (228887/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((228887/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (1063307963/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1063307963/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (460839/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((460839/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (851687/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((851687/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (288968634111/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((288968634111/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (460839/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((460839/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (3178719129/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((3178719129/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (717286081921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((717286081921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (1814313657/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((1814313657/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (20512998621/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((20512998621/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (148877/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((148877/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3066560620089/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3066560620089/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (851687/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((851687/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (93466014761/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((93466014761/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (30419675949/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((30419675949/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (539161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-539161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (7381213987/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-7381213987/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (271113/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-271113/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (148313/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-148313/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (87384776769/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87384776769/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (271113/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-271113/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (31533985239/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-31533985239/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (177170227669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-177170227669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (539161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-539161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (43898955537/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-43898955537/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (4487001379/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-4487001379/25000000000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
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
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 9 0 3 6 8
def clause : Clause := [[(-1,[36, 489]), (-1,[368, 49]), (-1,[68, 349]), (1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    signed_clause hs C58.terms (by
      have h := p.upper_area.2
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 48, 32], ⟨39, true, (36317/100000)⟩⟩, ⟨.polynomial 1, [64, 56, 62, 60, 20], ⟨13, true, (25013/200000)⟩⟩, ⟨.polynomial 2, [65, 44, 61, 49, 20], ⟨235, true, (219623/1000000)⟩⟩, ⟨.polynomial 3, [63, 33, 59, 41, 13], ⟨48, true, (60891/500000)⟩⟩, ⟨.polynomial 4, [49, 44, 48, 45, 17], ⟨146, true, (10857/62500)⟩⟩, ⟨.polynomial 5, [46, 35, 43, 36, 15], ⟨148, true, (5179/31250)⟩⟩, ⟨.polynomial 6, [67, 37, 61, 51, 17], ⟨14, true, (111509/500000)⟩⟩, ⟨.polynomial 7, [0, 31, 62, 35, 10], ⟨17, true, (25497/250000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (25497/250000)⟩, ⟨14, true, (111509/500000)⟩, ⟨148, true, (5179/31250)⟩, ⟨146, true, (10857/62500)⟩, ⟨48, true, (60891/500000)⟩, ⟨235, true, (219623/1000000)⟩, ⟨13, true, (25013/200000)⟩, ⟨39, true, (36317/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 32, 51, 36, 11], ⟨127, true, (11323/62500)⟩⟩, ⟨.polynomial 9, [50, 33, 45, 37, 12], ⟨137, true, (219691/1000000)⟩⟩, ⟨.polynomial 10, [9, 39, 63, 47, 24], ⟨359, true, (28311/200000)⟩⟩, ⟨.polynomial 11, [52, 61, 5, 69, 49, 63, 17], ⟨46, true, (53977/500000)⟩⟩, ⟨.polynomial 12, [54, 63, 43, 11, 53, 65, 20], ⟨49, true, (312789/1000000)⟩⟩, ⟨.polynomial 13, [58, 48, 41, 59, 4, 53, 25], ⟨136, true, (105849/1000000)⟩⟩, ⟨.polynomial 14, [45, 46, 38, 51, 42, 3, 19], ⟨457, true, (48911/500000)⟩⟩, ⟨.polynomial 15, [35, 8, 63, 10, 64, 43, 15], ⟨67, true, (137279/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (137279/1000000)⟩, ⟨457, true, (48911/500000)⟩, ⟨136, true, (105849/1000000)⟩, ⟨49, true, (312789/1000000)⟩, ⟨46, true, (53977/500000)⟩, ⟨359, true, (28311/200000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨127, true, (11323/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [38, 57, 48, 47, 5, 44, 16], ⟨357, true, (39119/200000)⟩⟩, ⟨.polynomial 17, [76, 45, 72, 56, 15, 2, 25], ⟨47, true, (82317/500000)⟩⟩, ⟨.polynomial 18, [76, 43, 52, 5, 68, 55, 34], ⟨469, true, (29233/250000)⟩⟩, ⟨.polynomial 19, [81, 43, 64, 73, 80, 4, 34], ⟨257, true, (25597/250000)⟩⟩, ⟨.polynomial 20, [62, 41, 51, 52, 61, 42, 28], ⟨479, true, (26467/250000)⟩⟩, ⟨.polynomial 21, [3, 69, 0], ⟨49, true, (181751/500000)⟩⟩, ⟨.polynomial 22, [76, 14, 46], ⟨15, true, (71997/250000)⟩⟩, ⟨.polynomial 23, [7, 71, 43], ⟨69, true, (323279/1000000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (323279/1000000)⟩, ⟨15, true, (71997/250000)⟩, ⟨49, true, (181751/500000)⟩, ⟨479, true, (26467/250000)⟩, ⟨257, true, (25597/250000)⟩, ⟨469, true, (29233/250000)⟩, ⟨47, true, (82317/500000)⟩, ⟨357, true, (39119/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [4, 15, 48], ⟨125, true, (94139/250000)⟩⟩, ⟨.polynomial 25, [65, 58, 6], ⟨349, true, (75733/250000)⟩⟩, ⟨.polynomial 26, [16, 58, 47], ⟨139, true, (405691/1000000)⟩⟩, ⟨.polynomial 27, [12, 55, 51], ⟨145, true, (141911/500000)⟩⟩, ⟨.polynomial 28, [56, 7, 49], ⟨149, true, (72967/250000)⟩⟩, ⟨.polynomial 29, [76], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 30, [7], ⟨13, true, (71997/250000)⟩⟩, ⟨.polynomial 31, [3], ⟨134, false, (358089/500000)⟩⟩]
def state3 : List Endpoint := [⟨134, false, (358089/500000)⟩, ⟨13, true, (71997/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, true, (72967/250000)⟩, ⟨145, true, (141911/500000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨349, true, (75733/250000)⟩, ⟨125, true, (94139/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [48, 66, 82, 90, 88, 74, 62], ⟨456, true, (16099/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 67, 83, 91, 26, 74, 27], ⟨146, true, (238083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 68, 84, 92, 16, 73, 60], ⟨467, true, (135973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [51, 69, 85, 93, 13, 9, 60], ⟨469, true, (10821/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [49, 76, 80, 82, 27, 26, 64], ⟨167, true, (127417/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [48, 61, 28, 17, 50, 47, 5], ⟨347, false, (642099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 24, 78, 43, 38], ⟨169, false, (139807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [1, 4, 74, 79, 8, 32, 31], ⟨16, true, (31781/200000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (31781/200000)⟩, ⟨169, false, (139807/250000)⟩, ⟨347, false, (642099/1000000)⟩, ⟨167, true, (127417/1000000)⟩, ⟨469, true, (10821/62500)⟩, ⟨467, true, (135973/1000000)⟩, ⟨146, true, (238083/1000000)⟩, ⟨456, true, (16099/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (31781/200000)⟩, ⟨169, false, (139807/250000)⟩, ⟨167, true, (127417/1000000)⟩, ⟨469, true, (10821/62500)⟩, ⟨467, true, (135973/1000000)⟩, ⟨146, true, (238083/1000000)⟩, ⟨456, true, (16099/125000)⟩, ⟨134, false, (358089/500000)⟩, ⟨13, true, (71997/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨149, true, (72967/250000)⟩, ⟨145, true, (141911/500000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨125, true, (94139/250000)⟩, ⟨69, true, (323279/1000000)⟩, ⟨15, true, (71997/250000)⟩, ⟨479, true, (26467/250000)⟩, ⟨257, true, (25597/250000)⟩, ⟨357, true, (39119/200000)⟩, ⟨46, true, (53977/500000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨148, true, (5179/31250)⟩, ⟨48, true, (60891/500000)⟩, ⟨235, true, (219623/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨148, false, (129065379521/200000000000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨234, false, (1814313657/3125000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨14, false, (148877/200000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨34, false, (93466014761/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (271113/500000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨34, true, (43898955537/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4487001379/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 23, 28, 30, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 84, 85, 87, 88, 90, 91, 93, 94, 99, 100, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [32, 45, 20, 18, 8, 15], ⟨17, true, (26433/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 46, 21, 19, 56, 50, 22], ⟨478, true, (54851/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [31, 44, 52, 22, 60, 13, 50], ⟨457, true, (126637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 48, 50, 0, 71, 70, 11], ⟨37, true, (70371/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [31, 49, 51, 1, 65, 27, 13], ⟨237, true, (248111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [32, 50, 52, 2, 65, 18], ⟨127, true, (186657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 51, 53, 3, 40, 13], ⟨347, false, (64851/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [34, 52, 54, 4, 33, 32], ⟨478, false, (45203/100000)⟩⟩]
def state5 : List Endpoint := [⟨478, false, (45203/100000)⟩, ⟨347, false, (64851/125000)⟩, ⟨127, true, (186657/1000000)⟩, ⟨237, true, (248111/1000000)⟩, ⟨37, true, (70371/200000)⟩, ⟨457, true, (126637/1000000)⟩, ⟨478, true, (54851/500000)⟩, ⟨17, true, (26433/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 50, 24, 55, 27, 8, 22], ⟨67, true, (81741/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 50, 51, 11, 20, 15, 57], ⟨457, true, (65343/500000)⟩⟩, ⟨.polynomial 0, [6, 72, 60], ⟨39, true, (107571/200000)⟩⟩, ⟨.polynomial 32, [77, 10, 56], ⟨15, true, (72933/250000)⟩⟩, ⟨.polynomial 33, [3, 74, 53], ⟨69, true, (174741/500000)⟩⟩, ⟨.polynomial 34, [30, 7, 58], ⟨125, true, (76409/200000)⟩⟩, ⟨.polynomial 35, [70, 67, 18], ⟨347, true, (321973/1000000)⟩⟩, ⟨.polynomial 36, [71, 66, 18], ⟨349, true, (11223/31250)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (11223/31250)⟩, ⟨347, true, (321973/1000000)⟩, ⟨125, true, (76409/200000)⟩, ⟨69, true, (174741/500000)⟩, ⟨15, true, (72933/250000)⟩, ⟨39, true, (107571/200000)⟩, ⟨457, true, (65343/500000)⟩, ⟨67, true, (81741/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [6, 63, 61], ⟨145, true, (158343/500000)⟩⟩, ⟨.polynomial 38, [85, 70, 13, 73, 10], ⟨36, true, (63013/500000)⟩⟩, ⟨.polynomial 39, [79, 30, 27, 2, 25], ⟨239, true, (9311/31250)⟩⟩, ⟨.polynomial 40, [80, 72, 14, 75, 12], ⟨236, true, (11811/125000)⟩⟩, ⟨.polynomial 41, [77, 73, 76, 40, 13], ⟨136, true, (136579/1000000)⟩⟩, ⟨.polynomial 5, [78, 70, 76, 4, 55], ⟨148, true, (173333/1000000)⟩⟩, ⟨.polynomial 42, [71, 32, 70, 0, 49], ⟨489, true, (23627/250000)⟩⟩, ⟨.polynomial 43, [31, 6, 11, 80, 55], ⟨14, true, (146407/500000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (146407/500000)⟩, ⟨489, true, (23627/250000)⟩, ⟨148, true, (173333/1000000)⟩, ⟨136, true, (136579/1000000)⟩, ⟨236, true, (11811/125000)⟩, ⟨239, true, (9311/31250)⟩, ⟨36, true, (63013/500000)⟩, ⟨145, true, (158343/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [0, 69, 12, 71, 51], ⟨17, true, (59377/500000)⟩⟩, ⟨.polynomial 8, [85, 70, 11, 72, 52], ⟨127, true, (46943/250000)⟩⟩, ⟨.polynomial 10, [15, 74, 91, 10, 62], ⟨359, true, (91539/500000)⟩⟩, ⟨.polynomial 44, [73, 16, 90, 11, 49, 78, 55], ⟨46, true, (4291/31250)⟩⟩, ⟨.polynomial 15, [69, 4, 90, 33, 15, 75, 52], ⟨67, true, (35771/200000)⟩⟩, ⟨.polynomial 16, [72, 86, 79, 12, 2, 76, 53], ⟨357, true, (211687/1000000)⟩⟩, ⟨.polynomial 17, [97, 77, 18, 15, 38, 20, 62], ⟨47, true, (4267/20000)⟩⟩, ⟨.polynomial 19, [101, 76, 91, 97, 100, 21, 68], ⟨257, true, (106493/1000000)⟩⟩]
def state8 : List Endpoint := [⟨257, true, (106493/1000000)⟩, ⟨47, true, (4267/20000)⟩, ⟨357, true, (211687/1000000)⟩, ⟨67, true, (35771/200000)⟩, ⟨46, true, (4291/31250)⟩, ⟨359, true, (91539/500000)⟩, ⟨127, true, (46943/250000)⟩, ⟨17, true, (59377/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨257, true, (106493/1000000)⟩, ⟨47, true, (4267/20000)⟩, ⟨357, true, (211687/1000000)⟩, ⟨67, true, (35771/200000)⟩, ⟨46, true, (4291/31250)⟩, ⟨127, true, (46943/250000)⟩, ⟨17, true, (59377/500000)⟩, ⟨14, true, (146407/500000)⟩, ⟨489, true, (23627/250000)⟩, ⟨148, true, (173333/1000000)⟩, ⟨136, true, (136579/1000000)⟩, ⟨236, true, (11811/125000)⟩, ⟨239, true, (9311/31250)⟩, ⟨36, true, (63013/500000)⟩, ⟨145, true, (158343/500000)⟩, ⟨349, true, (11223/31250)⟩, ⟨347, true, (321973/1000000)⟩, ⟨478, false, (45203/100000)⟩, ⟨347, false, (64851/125000)⟩, ⟨237, true, (248111/1000000)⟩, ⟨37, true, (70371/200000)⟩, ⟨478, true, (54851/500000)⟩, ⟨13, true, (71997/250000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨234, false, (1814313657/3125000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨34, false, (93466014761/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (271113/500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 27, 28, 30, 40, 44, 52, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [56, 61, 7, 51, 22, 45, 39], ⟨168, true, (69839/500000)⟩⟩, ⟨.polynomial 20, [58, 42, 15, 50, 57, 43, 33], ⟨479, true, (109983/1000000)⟩⟩, ⟨.polynomial 46, [15, 6, 57], ⟨34, true, (178169/500000)⟩⟩, ⟨.polynomial 21, [4, 63, 1], ⟨49, true, (416333/1000000)⟩⟩, ⟨.polynomial 22, [68, 10, 48], ⟨15, true, (152377/500000)⟩⟩, ⟨.polynomial 23, [8, 65, 45], ⟨69, true, (72971/200000)⟩⟩, ⟨.polynomial 47, [17, 64, 61], ⟨234, true, (35061/125000)⟩⟩, ⟨.polynomial 24, [7, 12, 51], ⟨125, true, (77453/200000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (77453/200000)⟩, ⟨234, true, (35061/125000)⟩, ⟨69, true, (72971/200000)⟩, ⟨15, true, (152377/500000)⟩, ⟨49, true, (416333/1000000)⟩, ⟨34, true, (178169/500000)⟩, ⟨479, true, (109983/1000000)⟩, ⟨168, true, (69839/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [54, 6, 49], ⟨149, true, (295983/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (35061/125000)⟩⟩, ⟨.polynomial 30, [5], ⟨13, true, (152377/500000)⟩⟩, ⟨.polynomial 31, [25], ⟨134, false, (341657/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 63, 73, 25, 19, 68, 21], ⟨146, true, (254793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 64, 74, 26, 14, 29, 34], ⟨467, true, (162397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [51, 65, 75, 27, 10, 29, 22], ⟨469, true, (192327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [50, 70, 73, 26, 20, 39, 61], ⟨167, true, (64237/500000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (64237/500000)⟩, ⟨469, true, (192327/1000000)⟩, ⟨467, true, (162397/1000000)⟩, ⟨146, true, (254793/1000000)⟩, ⟨134, false, (341657/500000)⟩, ⟨13, true, (152377/500000)⟩, ⟨123, true, (35061/125000)⟩, ⟨149, true, (295983/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 26, 71, 45, 41], ⟨169, false, (543377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [35, 3, 69, 72, 14, 37], ⟨36, true, (31737/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [36, 4, 70, 73, 7, 25, 24], ⟨16, true, (208177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [37, 5, 71, 74, 12, 38], ⟨236, true, (18951/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [38, 6, 72, 75, 8, 66], ⟨146, false, (210833/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [39, 7, 73, 76, 54, 38], ⟨468, false, (7999/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 66, 46, 24, 76, 70, 31], ⟨478, true, (56483/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [53, 22, 74, 33, 80, 37, 71], ⟨456, true, (67173/500000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (67173/500000)⟩, ⟨478, true, (56483/500000)⟩, ⟨468, false, (7999/25000)⟩, ⟨146, false, (210833/500000)⟩, ⟨236, true, (18951/200000)⟩, ⟨16, true, (208177/1000000)⟩, ⟨36, true, (31737/250000)⟩, ⟨169, false, (543377/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [53, 65, 73, 48, 81, 38, 71], ⟨457, true, (16391/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 69, 71, 0, 22, 90, 14], ⟨37, true, (72571/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [53, 70, 72, 1, 33, 21], ⟨17, true, (607/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [54, 71, 73, 2, 86, 19], ⟨127, true, (5901/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 72, 74, 3, 62, 16], ⟨347, false, (499297/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [54, 70, 27, 75, 33, 10, 23], ⟨67, true, (50141/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [55, 71, 28, 76, 23, 20, 42], ⟨237, true, (56807/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 71, 72, 15, 45, 7, 78], ⟨457, true, (3459/25000)⟩⟩]
def state12 : List Endpoint := [⟨457, true, (3459/25000)⟩, ⟨237, true, (56807/200000)⟩, ⟨67, true, (50141/250000)⟩, ⟨347, false, (499297/1000000)⟩, ⟨127, true, (5901/31250)⟩, ⟨17, true, (607/5000)⟩, ⟨37, true, (72571/200000)⟩, ⟨457, true, (16391/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨457, true, (3459/25000)⟩, ⟨237, true, (56807/200000)⟩, ⟨67, true, (50141/250000)⟩, ⟨347, false, (499297/1000000)⟩, ⟨127, true, (5901/31250)⟩, ⟨17, true, (607/5000)⟩, ⟨37, true, (72571/200000)⟩, ⟨478, true, (56483/500000)⟩, ⟨468, false, (7999/25000)⟩, ⟨146, false, (210833/500000)⟩, ⟨236, true, (18951/200000)⟩, ⟨36, true, (31737/250000)⟩, ⟨469, true, (192327/1000000)⟩, ⟨467, true, (162397/1000000)⟩, ⟨134, false, (341657/500000)⟩, ⟨13, true, (152377/500000)⟩, ⟨123, true, (35061/125000)⟩, ⟨149, true, (295983/1000000)⟩, ⟨257, true, (106493/1000000)⟩, ⟨46, true, (4291/31250)⟩, ⟨14, true, (146407/500000)⟩, ⟨148, true, (173333/1000000)⟩, ⟨478, false, (45203/100000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨234, false, (1814313657/3125000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨34, false, (93466014761/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (271113/500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23, 32, 36, 39, 41, 49, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 48, [11, 19, 55], ⟨34, true, (17863/50000)⟩⟩, ⟨.polynomial 0, [7, 61, 50], ⟨39, true, (109771/200000)⟩⟩, ⟨.polynomial 32, [66, 7, 46], ⟨15, true, (1537/5000)⟩⟩, ⟨.polynomial 33, [5, 63, 43], ⟨69, true, (96641/250000)⟩⟩, ⟨.polynomial 49, [14, 62, 59], ⟨234, true, (56151/200000)⟩⟩, ⟨.polynomial 34, [23, 9, 49], ⟨125, true, (15533/40000)⟩⟩, ⟨.polynomial 35, [61, 58, 19], ⟨347, true, (348397/1000000)⟩⟩, ⟨.polynomial 36, [62, 57, 19], ⟨349, true, (378327/1000000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (378327/1000000)⟩, ⟨347, true, (348397/1000000)⟩, ⟨125, true, (15533/40000)⟩, ⟨234, true, (56151/200000)⟩, ⟨69, true, (96641/250000)⟩, ⟨15, true, (1537/5000)⟩, ⟨39, true, (109771/200000)⟩, ⟨34, true, (17863/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [8, 54, 52], ⟨145, true, (8109/25000)⟩⟩, ⟨.polynomial 38, [8, 61, 15, 64, 12], ⟨36, true, (134129/1000000)⟩⟩, ⟨.polynomial 39, [5, 33, 26, 2, 24], ⟨239, true, (321983/1000000)⟩⟩, ⟨.polynomial 40, [6, 63, 12, 66, 14], ⟨236, true, (52599/500000)⟩⟩, ⟨.polynomial 41, [68, 64, 67, 36, 15], ⟨136, true, (35479/250000)⟩⟩, ⟨.polynomial 50, [12, 34, 33, 67, 27], ⟨48, true, (32619/250000)⟩⟩, ⟨.polynomial 5, [70, 62, 68, 5, 48], ⟨148, true, (87441/500000)⟩⟩, ⟨.polynomial 42, [63, 32, 62, 0, 42], ⟨489, true, (95659/1000000)⟩⟩]
def state14 : List Endpoint := [⟨489, true, (95659/1000000)⟩, ⟨148, true, (87441/500000)⟩, ⟨48, true, (32619/250000)⟩, ⟨136, true, (35479/250000)⟩, ⟨236, true, (52599/500000)⟩, ⟨239, true, (321983/1000000)⟩, ⟨36, true, (134129/1000000)⟩, ⟨145, true, (8109/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [31, 7, 13, 72, 48], ⟨14, true, (311769/1000000)⟩⟩, ⟨.polynomial 7, [0, 61, 14, 63, 44], ⟨17, true, (31447/250000)⟩⟩, ⟨.polynomial 8, [77, 62, 12, 64, 45], ⟨127, true, (189047/1000000)⟩⟩, ⟨.polynomial 10, [17, 66, 82, 11, 55], ⟨359, true, (3817/20000)⟩⟩, ⟨.polynomial 44, [65, 18, 81, 12, 6, 70, 48], ⟨46, true, (142553/1000000)⟩⟩, ⟨.polynomial 16, [63, 77, 70, 12, 1, 67, 46], ⟨357, true, (8593/40000)⟩⟩, ⟨.polynomial 17, [87, 68, 19, 15, 37, 22, 54], ⟨47, true, (234129/1000000)⟩⟩, ⟨.polynomial 51, [16, 66, 72, 14, 15, 67, 55], ⟨479, true, (114773/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (114773/1000000)⟩, ⟨47, true, (234129/1000000)⟩, ⟨357, true, (8593/40000)⟩, ⟨46, true, (142553/1000000)⟩, ⟨359, true, (3817/20000)⟩, ⟨127, true, (189047/1000000)⟩, ⟨17, true, (31447/250000)⟩, ⟨14, true, (311769/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [80, 85, 7, 75, 39, 69, 63], ⟨168, true, (144121/1000000)⟩⟩, ⟨.polynomial 52, [82, 0, 16, 76, 78, 70, 39], ⟨568, true, (148807/1000000)⟩⟩, ⟨.polynomial 46, [16, 5, 81], ⟨34, true, (184841/500000)⟩⟩, ⟨.polynomial 21, [4, 87, 3], ⟨49, true, (220951/500000)⟩⟩, ⟨.polynomial 22, [92, 10, 72], ⟨15, true, (77947/250000)⟩⟩, ⟨.polynomial 47, [17, 87, 84], ⟨234, true, (145599/500000)⟩⟩, ⟨.polynomial 53, [17, 81, 5], ⟨138, true, (379037/1000000)⟩⟩, ⟨.polynomial 54, [40, 39, 6], ⟨148, false, (119501/200000)⟩⟩]
def state16 : List Endpoint := [⟨148, false, (119501/200000)⟩, ⟨138, true, (379037/1000000)⟩, ⟨234, true, (145599/500000)⟩, ⟨15, true, (77947/250000)⟩, ⟨49, true, (220951/500000)⟩, ⟨34, true, (184841/500000)⟩, ⟨568, true, (148807/1000000)⟩, ⟨168, true, (144121/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [2], ⟨123, true, (145599/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (77947/250000)⟩⟩, ⟨.polynomial 31, [25], ⟨134, false, (16891/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 86, 96, 25, 18, 91, 20], ⟨146, true, (258987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 87, 97, 26, 13, 29, 43], ⟨467, true, (34489/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [74, 88, 98, 27, 9, 29, 21], ⟨469, true, (2507/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [73, 93, 96, 26, 19, 62, 84], ⟨167, true, (128679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 26, 94, 68, 64], ⟨169, false, (27003/50000)⟩⟩]
def state17 : List Endpoint := [⟨169, false, (27003/50000)⟩, ⟨167, true, (128679/1000000)⟩, ⟨469, true, (2507/12500)⟩, ⟨467, true, (34489/200000)⟩, ⟨146, true, (258987/1000000)⟩, ⟨134, false, (16891/25000)⟩, ⟨13, true, (77947/250000)⟩, ⟨123, true, (145599/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨169, false, (27003/50000)⟩, ⟨167, true, (128679/1000000)⟩, ⟨469, true, (2507/12500)⟩, ⟨467, true, (34489/200000)⟩, ⟨134, false, (16891/25000)⟩, ⟨13, true, (77947/250000)⟩, ⟨123, true, (145599/500000)⟩, ⟨148, false, (119501/200000)⟩, ⟨138, true, (379037/1000000)⟩, ⟨234, true, (145599/500000)⟩, ⟨15, true, (77947/250000)⟩, ⟨34, true, (184841/500000)⟩, ⟨568, true, (148807/1000000)⟩, ⟨168, true, (144121/1000000)⟩, ⟨479, true, (114773/1000000)⟩, ⟨357, true, (8593/40000)⟩, ⟨46, true, (142553/1000000)⟩, ⟨17, true, (31447/250000)⟩, ⟨14, true, (311769/1000000)⟩, ⟨148, true, (87441/500000)⟩, ⟨136, true, (35479/250000)⟩, ⟨239, true, (321983/1000000)⟩, ⟨145, true, (8109/25000)⟩, ⟨69, true, (96641/250000)⟩, ⟨39, true, (109771/200000)⟩, ⟨457, true, (3459/25000)⟩, ⟨237, true, (56807/200000)⟩, ⟨347, false, (499297/1000000)⟩, ⟨37, true, (72571/200000)⟩, ⟨478, false, (45203/100000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 27, 29, 31, 36, 38, 40, 41, 43, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [27, 3, 57, 60, 11, 28], ⟨36, true, (136443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [28, 4, 58, 61, 6, 19, 18], ⟨16, true, (224669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [29, 5, 59, 62, 11, 28], ⟨236, true, (107143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [30, 6, 60, 63, 7, 54], ⟨146, false, (203313/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [31, 7, 61, 64, 44, 33], ⟨468, false, (311517/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 54, 36, 20, 64, 58, 24], ⟨478, true, (113653/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [43, 19, 62, 26, 68, 28, 59], ⟨456, true, (16967/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [41, 56, 58, 32, 25, 17], ⟨17, true, (126679/1000000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (126679/1000000)⟩, ⟨456, true, (16967/125000)⟩, ⟨478, true, (113653/1000000)⟩, ⟨468, false, (311517/1000000)⟩, ⟨146, false, (203313/500000)⟩, ⟨236, true, (107143/1000000)⟩, ⟨16, true, (224669/1000000)⟩, ⟨36, true, (136443/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 57, 59, 33, 49, 12], ⟨347, false, (494741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [43, 58, 60, 34, 42, 16], ⟨478, false, (423639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 56, 24, 61, 21, 15, 34], ⟨37, true, (371711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 57, 25, 62, 27, 9, 34], ⟨67, true, (212713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [44, 58, 26, 63, 21, 18, 33], ⟨237, true, (74363/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 58, 59, 14, 35, 6, 65], ⟨457, true, (701/5000)⟩⟩, ⟨.polynomial 48, [13, 30, 74], ⟨34, true, (92999/250000)⟩⟩, ⟨.polynomial 0, [4, 79, 69], ⟨39, true, (557711/1000000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (557711/1000000)⟩, ⟨34, true, (92999/250000)⟩, ⟨457, true, (701/5000)⟩, ⟨237, true, (74363/250000)⟩, ⟨67, true, (212713/1000000)⟩, ⟨37, true, (371711/1000000)⟩, ⟨478, false, (423639/1000000)⟩, ⟨347, false, (494741/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [84, 8, 65], ⟨15, true, (312679/1000000)⟩⟩, ⟨.polynomial 33, [5, 81, 62], ⟨69, true, (398713/1000000)⟩⟩, ⟨.polynomial 49, [15, 81, 78], ⟨234, true, (293143/1000000)⟩⟩, ⟨.polynomial 35, [79, 76, 22], ⟨347, true, (71689/200000)⟩⟩, ⟨.polynomial 36, [80, 75, 22], ⟨349, true, (1208/3125)⟩⟩, ⟨.polynomial 37, [7, 72, 70], ⟨145, true, (1631/5000)⟩⟩, ⟨.polynomial 38, [7, 79, 11, 82, 13], ⟨36, true, (139799/1000000)⟩⟩, ⟨.polynomial 39, [4, 53, 29, 2, 27], ⟨239, true, (10707/31250)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (10707/31250)⟩, ⟨36, true, (139799/1000000)⟩, ⟨145, true, (1631/5000)⟩, ⟨349, true, (1208/3125)⟩, ⟨347, true, (71689/200000)⟩, ⟨234, true, (293143/1000000)⟩, ⟨69, true, (398713/1000000)⟩, ⟨15, true, (312679/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [5, 81, 11, 84, 15], ⟨236, true, (55509/500000)⟩⟩, ⟨.polynomial 41, [86, 82, 85, 56, 16], ⟨136, true, (71611/500000)⟩⟩, ⟨.polynomial 50, [11, 45, 44, 85, 30], ⟨48, true, (139201/1000000)⟩⟩, ⟨.polynomial 5, [88, 80, 86, 5, 68], ⟨148, true, (175253/1000000)⟩⟩, ⟨.polynomial 55, [87, 80, 7, 81, 69], ⟨489, true, (48389/500000)⟩⟩, ⟨.polynomial 43, [34, 7, 12, 90, 68], ⟨14, true, (318483/1000000)⟩⟩, ⟨.polynomial 7, [0, 79, 13, 81, 64], ⟨17, true, (4007/31250)⟩⟩, ⟨.polynomial 56, [62, 3, 39, 82, 35], ⟨178, true, (54579/500000)⟩⟩]
def state21 : List Endpoint := [⟨178, true, (54579/500000)⟩, ⟨17, true, (4007/31250)⟩, ⟨14, true, (318483/1000000)⟩, ⟨489, true, (48389/500000)⟩, ⟨148, true, (175253/1000000)⟩, ⟨48, true, (139201/1000000)⟩, ⟨136, true, (71611/500000)⟩, ⟨236, true, (55509/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨178, true, (54579/500000)⟩, ⟨17, true, (4007/31250)⟩, ⟨14, true, (318483/1000000)⟩, ⟨489, true, (48389/500000)⟩, ⟨148, true, (175253/1000000)⟩, ⟨48, true, (139201/1000000)⟩, ⟨136, true, (71611/500000)⟩, ⟨236, true, (55509/500000)⟩, ⟨239, true, (10707/31250)⟩, ⟨36, true, (139799/1000000)⟩, ⟨145, true, (1631/5000)⟩, ⟨349, true, (1208/3125)⟩, ⟨347, true, (71689/200000)⟩, ⟨69, true, (398713/1000000)⟩, ⟨15, true, (312679/1000000)⟩, ⟨39, true, (557711/1000000)⟩, ⟨457, true, (701/5000)⟩, ⟨237, true, (74363/250000)⟩, ⟨37, true, (371711/1000000)⟩, ⟨478, false, (423639/1000000)⟩, ⟨347, false, (494741/1000000)⟩, ⟨478, true, (113653/1000000)⟩, ⟨468, false, (311517/1000000)⟩, ⟨146, false, (203313/500000)⟩, ⟨134, false, (16891/25000)⟩, ⟨13, true, (77947/250000)⟩, ⟨568, true, (148807/1000000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 26, 27, 28, 36, 37, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 10, [15, 49, 64, 11, 39], ⟨359, true, (194653/1000000)⟩⟩, ⟨.polynomial 44, [48, 16, 63, 12, 6, 53, 33], ⟨46, true, (146033/1000000)⟩⟩, ⟨.polynomial 16, [46, 60, 53, 12, 1, 50, 31], ⟨357, true, (215971/1000000)⟩⟩, ⟨.polynomial 17, [69, 51, 17, 15, 28, 19, 39], ⟨47, true, (120897/500000)⟩⟩, ⟨.polynomial 51, [16, 49, 55, 14, 15, 50, 40], ⟨479, true, (11697/100000)⟩⟩, ⟨.polynomial 57, [60, 67, 19, 58, 30, 31, 46], ⟨168, true, (36873/250000)⟩⟩, ⟨.polynomial 52, [65, 0, 16, 59, 61, 53, 30], ⟨568, true, (151491/1000000)⟩⟩, ⟨.polynomial 46, [16, 5, 64], ⟨34, true, (23677/62500)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (23677/62500)⟩, ⟨568, true, (151491/1000000)⟩, ⟨168, true, (36873/250000)⟩, ⟨479, true, (11697/100000)⟩, ⟨47, true, (120897/500000)⟩, ⟨357, true, (215971/1000000)⟩, ⟨46, true, (146033/1000000)⟩, ⟨359, true, (194653/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [4, 69, 3], ⟨49, true, (112941/250000)⟩⟩, ⟨.polynomial 22, [74, 10, 55], ⟨15, true, (19639/62500)⟩⟩, ⟨.polynomial 47, [17, 70, 67], ⟨234, true, (148509/500000)⟩⟩, ⟨.polynomial 53, [17, 64, 5], ⟨138, true, (191857/500000)⟩⟩, ⟨.polynomial 54, [35, 34, 6], ⟨148, false, (570651/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (148509/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (19639/62500)⟩⟩, ⟨.polynomial 31, [25], ⟨134, false, (3369/5000)⟩⟩]
def state23 : List Endpoint := [⟨134, false, (3369/5000)⟩, ⟨13, true, (19639/62500)⟩, ⟨123, true, (148509/500000)⟩, ⟨148, false, (570651/1000000)⟩, ⟨138, true, (191857/500000)⟩, ⟨234, true, (148509/500000)⟩, ⟨15, true, (19639/62500)⟩, ⟨49, true, (112941/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [56, 69, 78, 25, 18, 74, 20], ⟨146, true, (130177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [57, 70, 79, 26, 13, 29, 38], ⟨467, true, (175857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 71, 80, 27, 9, 29, 21], ⟨469, true, (51081/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 72, 81, 28, 20, 47, 19], ⟨167, true, (5231/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 26, 77, 53, 49], ⟨169, false, (107849/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [41, 3, 75, 78, 13, 39], ⟨36, true, (35271/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [42, 4, 76, 79, 7, 24, 23], ⟨16, true, (115051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [43, 5, 77, 80, 12, 40], ⟨236, true, (55873/500000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (55873/500000)⟩, ⟨16, true, (115051/500000)⟩, ⟨36, true, (35271/250000)⟩, ⟨169, false, (107849/200000)⟩, ⟨167, true, (5231/40000)⟩, ⟨469, true, (51081/250000)⟩, ⟨467, true, (175857/1000000)⟩, ⟨146, true, (130177/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [44, 6, 78, 81, 8, 72], ⟨146, false, (403001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [45, 7, 79, 82, 62, 44], ⟨468, false, (37017/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 72, 54, 23, 82, 76, 30], ⟨478, true, (113857/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [61, 21, 80, 33, 86, 37, 77], ⟨456, true, (68127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [59, 74, 76, 44, 30, 18], ⟨17, true, (64269/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 75, 77, 45, 67, 13], ⟨347, false, (493649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [61, 76, 78, 46, 60, 17], ⟨478, false, (25481/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [60, 74, 26, 79, 23, 16, 46], ⟨37, true, (75363/200000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (75363/200000)⟩, ⟨478, false, (25481/62500)⟩, ⟨347, false, (493649/1000000)⟩, ⟨17, true, (64269/500000)⟩, ⟨456, true, (68127/500000)⟩, ⟨478, true, (113857/1000000)⟩, ⟨468, false, (37017/125000)⟩, ⟨146, false, (403001/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 75, 27, 80, 30, 9, 45], ⟨67, true, (218847/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [62, 76, 28, 81, 22, 19, 41], ⟨237, true, (306283/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 76, 77, 14, 44, 6, 83], ⟨457, true, (70339/500000)⟩⟩, ⟨.polynomial 48, [13, 33, 92], ⟨34, true, (380117/1000000)⟩⟩, ⟨.polynomial 0, [4, 97, 87], ⟨39, true, (112563/200000)⟩⟩, ⟨.polynomial 32, [102, 8, 83], ⟨15, true, (157269/500000)⟩⟩, ⟨.polynomial 33, [5, 99, 80], ⟨69, true, (404847/1000000)⟩⟩, ⟨.polynomial 49, [15, 99, 96], ⟨234, true, (148873/500000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (148873/500000)⟩, ⟨69, true, (404847/1000000)⟩, ⟨15, true, (157269/500000)⟩, ⟨39, true, (112563/200000)⟩, ⟨34, true, (380117/1000000)⟩, ⟨457, true, (70339/500000)⟩, ⟨237, true, (306283/1000000)⟩, ⟨67, true, (218847/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨234, true, (148873/500000)⟩, ⟨69, true, (404847/1000000)⟩, ⟨15, true, (157269/500000)⟩, ⟨39, true, (112563/200000)⟩, ⟨34, true, (380117/1000000)⟩, ⟨457, true, (70339/500000)⟩, ⟨237, true, (306283/1000000)⟩, ⟨37, true, (75363/200000)⟩, ⟨478, false, (25481/62500)⟩, ⟨347, false, (493649/1000000)⟩, ⟨478, true, (113857/1000000)⟩, ⟨468, false, (37017/125000)⟩, ⟨146, false, (403001/1000000)⟩, ⟨469, true, (51081/250000)⟩, ⟨467, true, (175857/1000000)⟩, ⟨134, false, (3369/5000)⟩, ⟨13, true, (19639/62500)⟩, ⟨123, true, (148509/500000)⟩, ⟨138, true, (191857/500000)⟩, ⟨568, true, (151491/1000000)⟩, ⟨14, true, (318483/1000000)⟩, ⟨148, true, (175253/1000000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 21, 22, 24, 25, 26, 28, 33, 42, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [52, 49, 14], ⟨347, true, (361857/1000000)⟩⟩, ⟨.polynomial 36, [53, 48, 14], ⟨349, true, (97581/250000)⟩⟩, ⟨.polynomial 37, [7, 45, 43], ⟨145, true, (163339/500000)⟩⟩, ⟨.polynomial 38, [7, 52, 10, 55, 12], ⟨36, true, (713/5000)⟩⟩, ⟨.polynomial 39, [4, 26, 21, 2, 19], ⟨239, true, (351329/1000000)⟩⟩, ⟨.polynomial 40, [5, 54, 11, 57, 14], ⟨236, true, (56897/500000)⟩⟩, ⟨.polynomial 41, [59, 55, 58, 29, 15], ⟨136, true, (143539/1000000)⟩⟩, ⟨.polynomial 50, [11, 28, 27, 58, 22], ⟨48, true, (5713/40000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (5713/40000)⟩, ⟨136, true, (143539/1000000)⟩, ⟨236, true, (56897/500000)⟩, ⟨239, true, (351329/1000000)⟩, ⟨36, true, (713/5000)⟩, ⟨145, true, (163339/500000)⟩, ⟨349, true, (97581/250000)⟩, ⟨347, true, (361857/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [61, 53, 59, 5, 41], ⟨148, true, (175349/1000000)⟩⟩, ⟨.polynomial 55, [60, 53, 7, 54, 42], ⟨489, true, (97537/1000000)⟩⟩, ⟨.polynomial 43, [26, 7, 12, 63, 41], ⟨14, true, (40097/125000)⟩⟩, ⟨.polynomial 7, [0, 52, 13, 54, 37], ⟨17, true, (32267/250000)⟩⟩, ⟨.polynomial 56, [35, 3, 30, 55, 27], ⟨178, true, (110133/1000000)⟩⟩, ⟨.polynomial 10, [16, 57, 72, 11, 47], ⟨359, true, (6141/31250)⟩⟩, ⟨.polynomial 44, [56, 17, 71, 12, 6, 61, 41], ⟨46, true, (36929/250000)⟩⟩, ⟨.polynomial 16, [54, 68, 61, 12, 1, 58, 39], ⟨357, true, (108223/500000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (108223/500000)⟩, ⟨46, true, (36929/250000)⟩, ⟨359, true, (6141/31250)⟩, ⟨178, true, (110133/1000000)⟩, ⟨17, true, (32267/250000)⟩, ⟨14, true, (40097/125000)⟩, ⟨489, true, (97537/1000000)⟩, ⟨148, true, (175349/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 17, [77, 59, 18, 15, 32, 21, 47], ⟨47, true, (244413/1000000)⟩⟩, ⟨.polynomial 51, [16, 57, 63, 14, 15, 58, 48], ⟨479, true, (58903/500000)⟩⟩, ⟨.polynomial 57, [68, 75, 20, 66, 34, 37, 54], ⟨168, true, (149111/1000000)⟩⟩, ⟨.polynomial 52, [73, 0, 16, 67, 69, 61, 34], ⟨568, true, (152327/1000000)⟩⟩, ⟨.polynomial 46, [16, 5, 72], ⟨34, true, (95829/250000)⟩⟩, ⟨.polynomial 21, [4, 77, 3], ⟨49, true, (455219/1000000)⟩⟩, ⟨.polynomial 22, [82, 10, 63], ⟨15, true, (78767/250000)⟩⟩, ⟨.polynomial 47, [17, 78, 75], ⟨234, true, (149897/500000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (149897/500000)⟩, ⟨15, true, (78767/250000)⟩, ⟨49, true, (455219/1000000)⟩, ⟨34, true, (95829/250000)⟩, ⟨568, true, (152327/1000000)⟩, ⟨168, true, (149111/1000000)⟩, ⟨479, true, (58903/500000)⟩, ⟨47, true, (244413/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [17, 72, 5], ⟨138, true, (7713/20000)⟩⟩, ⟨.polynomial 54, [37, 36, 6], ⟨148, false, (275013/500000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (149897/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (78767/250000)⟩⟩, ⟨.polynomial 31, [25], ⟨134, false, (336661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 77, 86, 25, 18, 82, 20], ⟨146, true, (163/625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 78, 87, 26, 13, 29, 40], ⟨467, true, (176999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [66, 79, 88, 27, 9, 29, 21], ⟨469, true, (103017/500000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (103017/500000)⟩, ⟨467, true, (176999/1000000)⟩, ⟨146, true, (163/625)⟩, ⟨134, false, (336661/500000)⟩, ⟨13, true, (78767/250000)⟩, ⟨123, true, (149897/500000)⟩, ⟨148, false, (275013/500000)⟩, ⟨138, true, (7713/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 80, 89, 28, 20, 55, 19], ⟨167, true, (26313/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 26, 85, 61, 57], ⟨169, false, (539039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [43, 3, 83, 86, 13, 41], ⟨36, true, (143203/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 4, 84, 87, 7, 24, 23], ⟨16, true, (371/1600)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [45, 5, 85, 88, 12, 42], ⟨236, true, (5709/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [46, 6, 86, 89, 8, 80], ⟨146, false, (50263/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [47, 7, 87, 90, 70, 46], ⟨468, false, (288319/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [70, 80, 62, 23, 90, 84, 30], ⟨478, true, (14241/125000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (14241/125000)⟩, ⟨468, false, (288319/1000000)⟩, ⟨146, false, (50263/125000)⟩, ⟨236, true, (5709/50000)⟩, ⟨16, true, (371/1600)⟩, ⟨36, true, (143203/1000000)⟩, ⟨169, false, (539039/1000000)⟩, ⟨167, true, (26313/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨478, true, (14241/125000)⟩, ⟨468, false, (288319/1000000)⟩, ⟨146, false, (50263/125000)⟩, ⟨236, true, (5709/50000)⟩, ⟨16, true, (371/1600)⟩, ⟨36, true, (143203/1000000)⟩, ⟨169, false, (539039/1000000)⟩, ⟨167, true, (26313/200000)⟩, ⟨469, true, (103017/500000)⟩, ⟨467, true, (176999/1000000)⟩, ⟨134, false, (336661/500000)⟩, ⟨13, true, (78767/250000)⟩, ⟨123, true, (149897/500000)⟩, ⟨148, false, (275013/500000)⟩, ⟨138, true, (7713/20000)⟩, ⟨234, true, (149897/500000)⟩, ⟨15, true, (78767/250000)⟩, ⟨34, true, (95829/250000)⟩, ⟨568, true, (152327/1000000)⟩, ⟨168, true, (149111/1000000)⟩, ⟨479, true, (58903/500000)⟩, ⟨46, true, (36929/250000)⟩, ⟨14, true, (40097/125000)⟩, ⟨148, true, (175349/1000000)⟩, ⟨136, true, (143539/1000000)⟩, ⟨239, true, (351329/1000000)⟩, ⟨145, true, (163339/500000)⟩, ⟨69, true, (404847/1000000)⟩, ⟨39, true, (112563/200000)⟩, ⟨457, true, (70339/500000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 29, 31, 33, 35, 37, 41, 43, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [37, 19, 56, 24, 62, 26, 53], ⟨456, true, (136449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [35, 50, 52, 30, 23, 17], ⟨17, true, (16147/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [36, 51, 53, 31, 43, 12], ⟨347, false, (98673/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [37, 52, 54, 32, 36, 16], ⟨478, false, (395451/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [36, 50, 24, 55, 21, 15, 32], ⟨37, true, (5926/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [37, 51, 25, 56, 26, 9, 32], ⟨67, true, (221611/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [38, 52, 26, 57, 21, 18, 31], ⟨237, true, (310263/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 52, 53, 14, 33, 6, 59], ⟨457, true, (35203/250000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (35203/250000)⟩, ⟨237, true, (310263/1000000)⟩, ⟨67, true, (221611/1000000)⟩, ⟨37, true, (5926/15625)⟩, ⟨478, false, (395451/1000000)⟩, ⟨347, false, (98673/200000)⟩, ⟨17, true, (16147/125000)⟩, ⟨456, true, (136449/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [13, 29, 68], ⟨34, true, (383919/1000000)⟩⟩, ⟨.polynomial 0, [4, 73, 63], ⟨39, true, (35329/62500)⟩⟩, ⟨.polynomial 32, [78, 8, 59], ⟨15, true, (39397/125000)⟩⟩, ⟨.polynomial 33, [5, 75, 56], ⟨69, true, (407611/1000000)⟩⟩, ⟨.polynomial 49, [15, 75, 72], ⟨234, true, (15009/50000)⟩⟩, ⟨.polynomial 35, [73, 70, 22], ⟨347, true, (362999/1000000)⟩⟩, ⟨.polynomial 36, [74, 69, 22], ⟨349, true, (196017/500000)⟩⟩, ⟨.polynomial 37, [7, 66, 64], ⟨145, true, (81703/250000)⟩⟩]
def state33 : List Endpoint := [⟨145, true, (81703/250000)⟩, ⟨349, true, (196017/500000)⟩, ⟨347, true, (362999/1000000)⟩, ⟨234, true, (15009/50000)⟩, ⟨69, true, (407611/1000000)⟩, ⟨15, true, (39397/125000)⟩, ⟨39, true, (35329/62500)⟩, ⟨34, true, (383919/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [7, 73, 11, 76, 13], ⟨36, true, (143861/1000000)⟩⟩, ⟨.polynomial 39, [4, 47, 29, 2, 27], ⟨239, true, (44427/125000)⟩⟩, ⟨.polynomial 40, [5, 75, 11, 78, 15], ⟨236, true, (115069/1000000)⟩⟩, ⟨.polynomial 41, [80, 76, 79, 50, 16], ⟨136, true, (71811/500000)⟩⟩, ⟨.polynomial 50, [11, 43, 42, 79, 30], ⟨48, true, (144287/1000000)⟩⟩, ⟨.polynomial 5, [82, 74, 80, 5, 62], ⟨148, true, (10961/62500)⟩⟩, ⟨.polynomial 55, [81, 74, 7, 75, 63], ⟨489, true, (48941/500000)⟩⟩, ⟨.polynomial 43, [34, 7, 12, 84, 62], ⟨14, true, (64311/200000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (64311/200000)⟩, ⟨489, true, (48941/500000)⟩, ⟨148, true, (10961/62500)⟩, ⟨48, true, (144287/1000000)⟩, ⟨136, true, (71811/500000)⟩, ⟨236, true, (115069/1000000)⟩, ⟨239, true, (44427/125000)⟩, ⟨36, true, (143861/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [0, 73, 13, 75, 58], ⟨17, true, (32339/250000)⟩⟩, ⟨.polynomial 56, [56, 3, 39, 76, 35], ⟨178, true, (110487/1000000)⟩⟩, ⟨.polynomial 10, [16, 78, 93, 11, 68], ⟨359, true, (197371/1000000)⟩⟩, ⟨.polynomial 44, [77, 17, 92, 12, 6, 82, 62], ⟨46, true, (74237/500000)⟩⟩, ⟨.polynomial 16, [75, 89, 82, 12, 1, 79, 60], ⟨357, true, (27081/125000)⟩⟩, ⟨.polynomial 17, [98, 80, 18, 15, 40, 21, 68], ⟨47, true, (15331/62500)⟩⟩, ⟨.polynomial 51, [16, 78, 84, 14, 15, 79, 69], ⟨479, true, (29533/250000)⟩⟩, ⟨.polynomial 57, [89, 96, 20, 87, 42, 49, 75], ⟨168, true, (3741/25000)⟩⟩]
def state35 : List Endpoint := [⟨168, true, (3741/25000)⟩, ⟨479, true, (29533/250000)⟩, ⟨47, true, (15331/62500)⟩, ⟨357, true, (27081/125000)⟩, ⟨46, true, (74237/500000)⟩, ⟨359, true, (197371/1000000)⟩, ⟨178, true, (110487/1000000)⟩, ⟨17, true, (32339/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨168, true, (3741/25000)⟩, ⟨479, true, (29533/250000)⟩, ⟨47, true, (15331/62500)⟩, ⟨357, true, (27081/125000)⟩, ⟨46, true, (74237/500000)⟩, ⟨178, true, (110487/1000000)⟩, ⟨17, true, (32339/250000)⟩, ⟨14, true, (64311/200000)⟩, ⟨489, true, (48941/500000)⟩, ⟨148, true, (10961/62500)⟩, ⟨136, true, (71811/500000)⟩, ⟨236, true, (115069/1000000)⟩, ⟨239, true, (44427/125000)⟩, ⟨36, true, (143861/1000000)⟩, ⟨145, true, (81703/250000)⟩, ⟨349, true, (196017/500000)⟩, ⟨347, true, (362999/1000000)⟩, ⟨69, true, (407611/1000000)⟩, ⟨39, true, (35329/62500)⟩, ⟨457, true, (35203/250000)⟩, ⟨237, true, (310263/1000000)⟩, ⟨37, true, (5926/15625)⟩, ⟨478, false, (395451/1000000)⟩, ⟨347, false, (98673/200000)⟩, ⟨478, true, (14241/125000)⟩, ⟨468, false, (288319/1000000)⟩, ⟨146, false, (50263/125000)⟩, ⟨134, false, (336661/500000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨458, false, (339186973641/1000000000000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨345, true, (148313/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 27, 28, 29, 32, 33, 34, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [60, 0, 14, 54, 56, 48, 27], ⟨568, true, (15257/100000)⟩⟩, ⟨.polynomial 46, [14, 5, 59], ⟨34, true, (77067/200000)⟩⟩, ⟨.polynomial 21, [4, 64, 3], ⟨49, true, (114107/250000)⟩⟩, ⟨.polynomial 22, [69, 9, 50], ⟨15, true, (78839/250000)⟩⟩, ⟨.polynomial 47, [15, 65, 62], ⟨234, true, (301069/1000000)⟩⟩, ⟨.polynomial 53, [15, 59, 5], ⟨138, true, (193131/500000)⟩⟩, ⟨.polynomial 54, [32, 31, 6], ⟨148, false, (540783/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (301069/1000000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (301069/1000000)⟩, ⟨148, false, (540783/1000000)⟩, ⟨138, true, (193131/500000)⟩, ⟨234, true, (301069/1000000)⟩, ⟨15, true, (78839/250000)⟩, ⟨49, true, (114107/250000)⟩, ⟨34, true, (77067/200000)⟩, ⟨568, true, (15257/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [4], ⟨13, true, (78839/250000)⟩⟩, ⟨.polynomial 31, [23], ⟨134, false, (168297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 64, 73, 23, 17, 69, 19], ⟨146, true, (65237/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 65, 74, 24, 13, 27, 35], ⟨467, true, (22173/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [53, 66, 75, 25, 9, 27, 20], ⟨469, true, (206751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 67, 76, 26, 19, 42, 18], ⟨167, true, (131849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [4, 3, 24, 72, 48, 44], ⟨169, false, (67373/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [38, 3, 70, 73, 13, 36], ⟨36, true, (144127/1000000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (144127/1000000)⟩, ⟨169, false, (67373/125000)⟩, ⟨167, true, (131849/1000000)⟩, ⟨469, true, (206751/1000000)⟩, ⟨467, true, (22173/125000)⟩, ⟨146, true, (65237/250000)⟩, ⟨134, false, (168297/250000)⟩, ⟨13, true, (78839/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [39, 4, 71, 74, 7, 23, 22], ⟨16, true, (11623/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [40, 5, 72, 75, 12, 37], ⟨236, true, (28809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [41, 6, 73, 76, 8, 67], ⟨146, false, (50233/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [42, 7, 74, 77, 57, 41], ⟨468, false, (4416/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 67, 49, 23, 77, 71, 29], ⟨478, true, (56977/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [56, 21, 75, 31, 81, 35, 72], ⟨456, true, (136509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [54, 69, 71, 41, 29, 18], ⟨17, true, (8087/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 70, 72, 42, 62, 13], ⟨347, false, (98657/200000)⟩⟩]
def state38 : List Endpoint := [⟨347, false, (98657/200000)⟩, ⟨17, true, (8087/62500)⟩, ⟨456, true, (136509/1000000)⟩, ⟨478, true, (56977/500000)⟩, ⟨468, false, (4416/15625)⟩, ⟨146, false, (50233/125000)⟩, ⟨236, true, (28809/250000)⟩, ⟨16, true, (11623/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [56, 71, 73, 43, 55, 17], ⟨478, false, (97491/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 69, 26, 74, 23, 16, 43], ⟨37, true, (380343/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [56, 70, 27, 75, 30, 9, 43], ⟨67, true, (27849/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [57, 71, 28, 76, 22, 19, 39], ⟨237, true, (312109/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 71, 72, 14, 42, 6, 78], ⟨457, true, (2817/20000)⟩⟩, ⟨.polynomial 48, [13, 33, 87], ⟨34, true, (385601/1000000)⟩⟩, ⟨.polynomial 0, [4, 92, 82], ⟨39, true, (566343/1000000)⟩⟩, ⟨.polynomial 32, [97, 8, 78], ⟨15, true, (4928/15625)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (4928/15625)⟩, ⟨39, true, (566343/1000000)⟩, ⟨34, true, (385601/1000000)⟩, ⟨457, true, (2817/20000)⟩, ⟨237, true, (312109/1000000)⟩, ⟨67, true, (27849/125000)⟩, ⟨37, true, (380343/1000000)⟩, ⟨478, false, (97491/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨15, true, (4928/15625)⟩, ⟨39, true, (566343/1000000)⟩, ⟨34, true, (385601/1000000)⟩, ⟨457, true, (2817/20000)⟩, ⟨237, true, (312109/1000000)⟩, ⟨67, true, (27849/125000)⟩, ⟨37, true, (380343/1000000)⟩, ⟨478, false, (97491/250000)⟩, ⟨347, false, (98657/200000)⟩, ⟨478, true, (56977/500000)⟩, ⟨468, false, (4416/15625)⟩, ⟨146, false, (50233/125000)⟩, ⟨236, true, (28809/250000)⟩, ⟨469, true, (206751/1000000)⟩, ⟨467, true, (22173/125000)⟩, ⟨134, false, (168297/250000)⟩, ⟨13, true, (78839/250000)⟩, ⟨123, true, (301069/1000000)⟩, ⟨148, false, (540783/1000000)⟩, ⟨138, true, (193131/500000)⟩, ⟨568, true, (15257/100000)⟩, ⟨14, true, (64311/200000)⟩, ⟨148, true, (10961/62500)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨145, false, (228887/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨135, false, (851687/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 19, 20, 22, 23, 24, 25, 26, 31, 39, 41, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [5, 55, 37], ⟨69, true, (51099/125000)⟩⟩, ⟨.polynomial 49, [13, 55, 53], ⟨234, true, (75309/250000)⟩⟩, ⟨.polynomial 35, [54, 51, 16], ⟨347, true, (45423/125000)⟩⟩, ⟨.polynomial 36, [55, 50, 16], ⟨349, true, (392751/1000000)⟩⟩, ⟨.polynomial 37, [7, 47, 45], ⟨145, true, (6537/20000)⟩⟩, ⟨.polynomial 38, [7, 54, 11, 57, 13], ⟨36, true, (36101/250000)⟩⟩, ⟨.polynomial 39, [4, 29, 23, 2, 21], ⟨239, true, (178593/500000)⟩⟩, ⟨.polynomial 40, [5, 56, 11, 59, 15], ⟨236, true, (23127/200000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (23127/200000)⟩, ⟨239, true, (178593/500000)⟩, ⟨36, true, (36101/250000)⟩, ⟨145, true, (6537/20000)⟩, ⟨349, true, (392751/1000000)⟩, ⟨347, true, (45423/125000)⟩, ⟨234, true, (75309/250000)⟩, ⟨69, true, (51099/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [61, 57, 60, 32, 16], ⟨136, true, (28729/200000)⟩⟩, ⟨.polynomial 50, [11, 31, 30, 60, 24], ⟨48, true, (144877/1000000)⟩⟩, ⟨.polynomial 5, [63, 55, 61, 5, 28], ⟨345, true, (149457/1000000)⟩⟩, ⟨.polynomial 5, [64, 56, 62, 6, 44], ⟨148, true, (21923/125000)⟩⟩, ⟨.polynomial 55, [63, 56, 8, 57, 45], ⟨489, true, (98027/1000000)⟩⟩, ⟨.polynomial 43, [29, 8, 13, 66, 44], ⟨14, true, (321817/1000000)⟩⟩, ⟨.polynomial 7, [0, 55, 14, 57, 40], ⟨17, true, (129453/1000000)⟩⟩, ⟨.polynomial 56, [39, 3, 34, 58, 30], ⟨178, true, (110597/1000000)⟩⟩]
def state41 : List Endpoint := [⟨178, true, (110597/1000000)⟩, ⟨17, true, (129453/1000000)⟩, ⟨14, true, (321817/1000000)⟩, ⟨489, true, (98027/1000000)⟩, ⟨148, true, (21923/125000)⟩, ⟨345, true, (149457/1000000)⟩, ⟨48, true, (144877/1000000)⟩, ⟨136, true, (28729/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 10, [17, 60, 74, 12, 50], ⟨359, true, (197737/1000000)⟩⟩, ⟨.polynomial 44, [59, 18, 73, 13, 7, 64, 44], ⟨46, true, (37199/250000)⟩⟩, ⟨.polynomial 16, [57, 71, 64, 13, 1, 61, 43], ⟨357, true, (21673/100000)⟩⟩, ⟨.polynomial 17, [79, 62, 19, 16, 35, 22, 50], ⟨47, true, (30699/125000)⟩⟩, ⟨.polynomial 51, [17, 60, 66, 15, 16, 61, 51], ⟨479, true, (7391/62500)⟩⟩, ⟨.polynomial 57, [71, 77, 21, 69, 37, 41, 57], ⟨168, true, (29961/200000)⟩⟩, ⟨.polynomial 52, [11, 0, 17, 70, 72, 64, 37], ⟨568, true, (152897/1000000)⟩⟩, ⟨.polynomial 46, [17, 5, 75], ⟨34, true, (1931/5000)⟩⟩]
def state42 : List Endpoint := [⟨34, true, (1931/5000)⟩, ⟨568, true, (152897/1000000)⟩, ⟨168, true, (29961/200000)⟩, ⟨479, true, (7391/62500)⟩, ⟨47, true, (30699/125000)⟩, ⟨357, true, (21673/100000)⟩, ⟨46, true, (37199/250000)⟩, ⟨359, true, (197737/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 21, [4, 79, 3], ⟨49, true, (28553/62500)⟩⟩, ⟨.polynomial 22, [84, 10, 66], ⟨15, true, (315453/1000000)⟩⟩, ⟨.polynomial 47, [18, 80, 78], ⟨234, true, (60327/200000)⟩⟩, ⟨.polynomial 53, [18, 75, 5], ⟨138, true, (7729/20000)⟩⟩, ⟨.polynomial 54, [39, 38, 6], ⟨148, false, (534683/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (60327/200000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (315453/1000000)⟩⟩, ⟨.polynomial 31, [26], ⟨134, false, (13463/20000)⟩⟩]
def state43 : List Endpoint := [⟨134, false, (13463/20000)⟩, ⟨13, true, (315453/1000000)⟩, ⟨123, true, (60327/200000)⟩, ⟨148, false, (534683/1000000)⟩, ⟨138, true, (7729/20000)⟩, ⟨234, true, (60327/200000)⟩, ⟨15, true, (315453/1000000)⟩, ⟨49, true, (28553/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 58, [21], ⟨135, false, (850543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 81, 89, 27, 19, 86, 21], ⟨146, true, (260997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 82, 90, 28, 14, 31, 43], ⟨467, true, (35503/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 83, 91, 29, 10, 31, 22], ⟨469, true, (207037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 84, 92, 30, 21, 60, 20], ⟨167, true, (65969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 3, 28, 89, 65, 62], ⟨169, false, (67371/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [46, 3, 87, 90, 14, 44], ⟨36, true, (144517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [47, 4, 88, 91, 8, 25, 24], ⟨16, true, (116327/500000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (116327/500000)⟩, ⟨36, true, (144517/1000000)⟩, ⟨169, false, (67371/125000)⟩, ⟨167, true, (65969/500000)⟩, ⟨469, true, (207037/1000000)⟩, ⟨467, true, (35503/200000)⟩, ⟨146, true, (260997/1000000)⟩, ⟨135, false, (850543/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨16, true, (116327/500000)⟩, ⟨36, true, (144517/1000000)⟩, ⟨169, false, (67371/125000)⟩, ⟨167, true, (65969/500000)⟩, ⟨469, true, (207037/1000000)⟩, ⟨467, true, (35503/200000)⟩, ⟨135, false, (850543/1000000)⟩, ⟨134, false, (13463/20000)⟩, ⟨13, true, (315453/1000000)⟩, ⟨123, true, (60327/200000)⟩, ⟨148, false, (534683/1000000)⟩, ⟨138, true, (7729/20000)⟩, ⟨234, true, (60327/200000)⟩, ⟨15, true, (315453/1000000)⟩, ⟨34, true, (1931/5000)⟩, ⟨568, true, (152897/1000000)⟩, ⟨168, true, (29961/200000)⟩, ⟨479, true, (7391/62500)⟩, ⟨357, true, (21673/100000)⟩, ⟨46, true, (37199/250000)⟩, ⟨14, true, (321817/1000000)⟩, ⟨148, true, (21923/125000)⟩, ⟨345, true, (149457/1000000)⟩, ⟨136, true, (28729/200000)⟩, ⟨239, true, (178593/500000)⟩, ⟨145, true, (6537/20000)⟩, ⟨69, true, (51099/125000)⟩, ⟨39, true, (566343/1000000)⟩, ⟨457, true, (2817/20000)⟩, ⟨237, true, (312109/1000000)⟩, ⟨478, false, (97491/250000)⟩, ⟨347, false, (98657/200000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨145, false, (228887/500000)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨348, false, (288968634111/1000000000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 26, 28, 29, 31, 33, 35, 39, 41, 43, 44, 47, 48, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [31, 5, 56, 59, 12, 29], ⟨236, true, (11571/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [32, 6, 57, 60, 8, 51], ⟨146, false, (100449/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [33, 7, 58, 61, 41, 32], ⟨468, false, (280099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [9, 51, 36, 21, 41, 40], ⟨378, false, (555363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [10, 52, 37, 22, 62, 56, 25], ⟨478, true, (14249/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [42, 21, 60, 28, 27, 30, 57], ⟨456, true, (17097/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [41, 54, 56, 34, 26, 19], ⟨17, true, (25893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 55, 57, 35, 47, 14], ⟨347, false, (493263/1000000)⟩⟩]
def state45 : List Endpoint := [⟨347, false, (493263/1000000)⟩, ⟨17, true, (25893/200000)⟩, ⟨456, true, (17097/125000)⟩, ⟨478, true, (14249/125000)⟩, ⟨378, false, (555363/1000000)⟩, ⟨468, false, (280099/1000000)⟩, ⟨146, false, (100449/250000)⟩, ⟨236, true, (11571/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 53, 25, 58, 22, 16, 35], ⟨37, true, (76159/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 54, 26, 59, 28, 9, 35], ⟨67, true, (111639/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [44, 55, 27, 60, 22, 19, 34], ⟨237, true, (7823/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 55, 56, 14, 36, 5, 62], ⟨457, true, (17613/125000)⟩⟩, ⟨.polynomial 48, [13, 31, 71], ⟨34, true, (386313/1000000)⟩⟩, ⟨.polynomial 0, [4, 75, 66], ⟨39, true, (113359/200000)⟩⟩, ⟨.polynomial 32, [80, 7, 62], ⟨15, true, (63093/200000)⟩⟩, ⟨.polynomial 33, [5, 77, 59], ⟨69, true, (204639/500000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (204639/500000)⟩, ⟨15, true, (63093/200000)⟩, ⟨39, true, (113359/200000)⟩, ⟨34, true, (386313/1000000)⟩, ⟨457, true, (17613/125000)⟩, ⟨237, true, (7823/25000)⟩, ⟨67, true, (111639/500000)⟩, ⟨37, true, (76159/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [15, 77, 75], ⟨234, true, (30171/100000)⟩⟩, ⟨.polynomial 35, [76, 73, 22], ⟨347, true, (72703/200000)⟩⟩, ⟨.polynomial 36, [77, 72, 22], ⟨349, true, (393037/1000000)⟩⟩, ⟨.polynomial 37, [7, 69, 67], ⟨145, true, (40863/125000)⟩⟩, ⟨.polynomial 38, [7, 76, 11, 79, 12], ⟨36, true, (14463/100000)⟩⟩, ⟨.polynomial 39, [4, 53, 30, 2, 28], ⟨239, true, (357951/1000000)⟩⟩, ⟨.polynomial 40, [5, 78, 11, 81, 14], ⟨236, true, (57941/500000)⟩⟩, ⟨.polynomial 41, [83, 79, 82, 56, 15], ⟨136, true, (35913/250000)⟩⟩]
def state47 : List Endpoint := [⟨136, true, (35913/250000)⟩, ⟨236, true, (57941/500000)⟩, ⟨239, true, (357951/1000000)⟩, ⟨36, true, (14463/100000)⟩, ⟨145, true, (40863/125000)⟩, ⟨349, true, (393037/1000000)⟩, ⟨347, true, (72703/200000)⟩, ⟨234, true, (30171/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [11, 45, 44, 82, 31], ⟨48, true, (145111/1000000)⟩⟩, ⟨.polynomial 5, [85, 77, 83, 5, 35], ⟨345, true, (151171/1000000)⟩⟩, ⟨.polynomial 5, [86, 78, 84, 6, 66], ⟨148, true, (35079/200000)⟩⟩, ⟨.polynomial 55, [85, 78, 8, 79, 67], ⟨489, true, (19617/200000)⟩⟩, ⟨.polynomial 43, [36, 8, 13, 88, 34], ⟨14, true, (161177/500000)⟩⟩, ⟨.polynomial 7, [0, 77, 14, 79, 64], ⟨17, true, (129577/1000000)⟩⟩, ⟨.polynomial 56, [63, 3, 41, 80, 37], ⟨178, true, (13829/125000)⟩⟩, ⟨.polynomial 10, [17, 82, 96, 12, 72], ⟨359, true, (39577/200000)⟩⟩]
def state48 : List Endpoint := [⟨359, true, (39577/200000)⟩, ⟨178, true, (13829/125000)⟩, ⟨17, true, (129577/1000000)⟩, ⟨14, true, (161177/500000)⟩, ⟨489, true, (19617/200000)⟩, ⟨148, true, (35079/200000)⟩, ⟨345, true, (151171/1000000)⟩, ⟨48, true, (145111/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨359, true, (39577/200000)⟩, ⟨178, true, (13829/125000)⟩, ⟨17, true, (129577/1000000)⟩, ⟨14, true, (161177/500000)⟩, ⟨489, true, (19617/200000)⟩, ⟨148, true, (35079/200000)⟩, ⟨345, true, (151171/1000000)⟩, ⟨48, true, (145111/1000000)⟩, ⟨136, true, (35913/250000)⟩, ⟨236, true, (57941/500000)⟩, ⟨239, true, (357951/1000000)⟩, ⟨36, true, (14463/100000)⟩, ⟨145, true, (40863/125000)⟩, ⟨349, true, (393037/1000000)⟩, ⟨347, true, (72703/200000)⟩, ⟨69, true, (204639/500000)⟩, ⟨15, true, (63093/200000)⟩, ⟨39, true, (113359/200000)⟩, ⟨457, true, (17613/125000)⟩, ⟨237, true, (7823/25000)⟩, ⟨37, true, (76159/200000)⟩, ⟨347, false, (493263/1000000)⟩, ⟨478, true, (14249/125000)⟩, ⟨378, false, (555363/1000000)⟩, ⟨468, false, (280099/1000000)⟩, ⟨146, false, (100449/250000)⟩, ⟨135, false, (850543/1000000)⟩, ⟨134, false, (13463/20000)⟩, ⟨13, true, (315453/1000000)⟩, ⟨568, true, (152897/1000000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨145, false, (228887/500000)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (460839/1000000)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 27, 28, 29, 30, 38, 39, 40, 47, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [46, 20, 60, 14, 7, 53, 23], ⟨46, true, (7447/50000)⟩⟩, ⟨.polynomial 16, [44, 58, 51, 13, 1, 48, 33], ⟨357, true, (216771/1000000)⟩⟩, ⟨.polynomial 17, [66, 49, 18, 16, 30, 20, 28], ⟨47, true, (246039/1000000)⟩⟩, ⟨.polynomial 51, [17, 47, 53, 15, 16, 48, 29], ⟨479, true, (118467/1000000)⟩⟩, ⟨.polynomial 57, [58, 64, 20, 56, 32, 33, 44], ⟨168, true, (149951/1000000)⟩⟩, ⟨.polynomial 52, [11, 0, 17, 57, 59, 51, 32], ⟨568, true, (153327/1000000)⟩⟩, ⟨.polynomial 46, [17, 5, 62], ⟨34, true, (38657/100000)⟩⟩, ⟨.polynomial 21, [4, 66, 3], ⟨49, true, (228753/500000)⟩⟩]
def state49 : List Endpoint := [⟨49, true, (228753/500000)⟩, ⟨34, true, (38657/100000)⟩, ⟨568, true, (153327/1000000)⟩, ⟨168, true, (149951/1000000)⟩, ⟨479, true, (118467/1000000)⟩, ⟨47, true, (246039/1000000)⟩, ⟨357, true, (216771/1000000)⟩, ⟨46, true, (7447/50000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 22, [71, 10, 53], ⟨15, true, (315577/1000000)⟩⟩, ⟨.polynomial 47, [18, 67, 65], ⟨234, true, (150941/500000)⟩⟩, ⟨.polynomial 53, [18, 62, 5], ⟨138, true, (386603/1000000)⟩⟩, ⟨.polynomial 54, [36, 35, 6], ⟨148, false, (66493/125000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (150941/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (315577/1000000)⟩⟩, ⟨.polynomial 31, [26], ⟨134, false, (84137/125000)⟩⟩, ⟨.polynomial 58, [21], ⟨135, false, (848829/1000000)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (848829/1000000)⟩, ⟨134, false, (84137/125000)⟩, ⟨13, true, (315577/1000000)⟩, ⟨123, true, (150941/500000)⟩, ⟨148, false, (66493/125000)⟩, ⟨138, true, (386603/1000000)⟩, ⟨234, true, (150941/500000)⟩, ⟨15, true, (315577/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 68, 76, 27, 19, 73, 21], ⟨146, true, (130547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 69, 77, 28, 14, 31, 39], ⟨467, true, (177637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [57, 70, 78, 29, 10, 31, 22], ⟨469, true, (207233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 71, 79, 30, 21, 50, 20], ⟨167, true, (65991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 3, 28, 76, 54, 52], ⟨169, false, (269477/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [42, 3, 74, 77, 14, 41], ⟨36, true, (144679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [43, 4, 75, 78, 8, 25, 24], ⟨16, true, (116453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [44, 5, 76, 79, 13, 42], ⟨236, true, (23183/200000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (23183/200000)⟩, ⟨16, true, (116453/500000)⟩, ⟨36, true, (144679/1000000)⟩, ⟨169, false, (269477/500000)⟩, ⟨167, true, (65991/500000)⟩, ⟨469, true, (207233/1000000)⟩, ⟨467, true, (177637/1000000)⟩, ⟨146, true, (130547/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [8, 69, 55, 22, 60, 59], ⟨378, false, (138773/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [9, 70, 56, 23, 80, 74, 30], ⟨478, true, (114041/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [61, 21, 78, 34, 32, 38, 75], ⟨456, true, (137167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [60, 72, 74, 45, 30, 18], ⟨17, true, (81/625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 73, 75, 46, 65, 13], ⟨347, false, (493231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [61, 71, 25, 76, 22, 15, 46], ⟨37, true, (95259/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [62, 72, 26, 77, 29, 7, 45], ⟨67, true, (111779/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [63, 73, 27, 78, 21, 18, 41], ⟨237, true, (39159/125000)⟩⟩]
def state52 : List Endpoint := [⟨237, true, (39159/125000)⟩, ⟨67, true, (111779/500000)⟩, ⟨37, true, (95259/250000)⟩, ⟨347, false, (493231/1000000)⟩, ⟨17, true, (81/625)⟩, ⟨456, true, (137167/1000000)⟩, ⟨478, true, (114041/1000000)⟩, ⟨378, false, (138773/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨237, true, (39159/125000)⟩, ⟨67, true, (111779/500000)⟩, ⟨37, true, (95259/250000)⟩, ⟨347, false, (493231/1000000)⟩, ⟨17, true, (81/625)⟩, ⟨456, true, (137167/1000000)⟩, ⟨478, true, (114041/1000000)⟩, ⟨378, false, (138773/250000)⟩, ⟨236, true, (23183/200000)⟩, ⟨36, true, (144679/1000000)⟩, ⟨169, false, (269477/500000)⟩, ⟨167, true, (65991/500000)⟩, ⟨469, true, (207233/1000000)⟩, ⟨467, true, (177637/1000000)⟩, ⟨135, false, (848829/1000000)⟩, ⟨134, false, (84137/125000)⟩, ⟨13, true, (315577/1000000)⟩, ⟨123, true, (150941/500000)⟩, ⟨148, false, (66493/125000)⟩, ⟨138, true, (386603/1000000)⟩, ⟨568, true, (153327/1000000)⟩, ⟨46, true, (7447/50000)⟩, ⟨14, true, (161177/500000)⟩, ⟨148, true, (35079/200000)⟩, ⟨145, true, (40863/125000)⟩, ⟨139, true, (405691/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨145, false, (228887/500000)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (460839/1000000)⟩, ⟨49, false, (20512998621/25000000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨35, false, (851687/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (539161/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 26, 31, 35, 37, 44, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 35, 36, 11, 24, 5, 42], ⟨457, true, (70491/500000)⟩⟩, ⟨.polynomial 48, [10, 22, 51], ⟨34, true, (386619/1000000)⟩⟩, ⟨.polynomial 0, [4, 55, 46], ⟨39, true, (141759/250000)⟩⟩, ⟨.polynomial 32, [60, 7, 42], ⟨15, true, (789/2500)⟩⟩, ⟨.polynomial 33, [5, 57, 39], ⟨69, true, (204779/500000)⟩⟩, ⟨.polynomial 49, [13, 57, 55], ⟨234, true, (60383/200000)⟩⟩, ⟨.polynomial 35, [56, 53, 19], ⟨347, true, (363637/1000000)⟩⟩, ⟨.polynomial 36, [57, 52, 19], ⟨349, true, (393233/1000000)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (393233/1000000)⟩, ⟨347, true, (363637/1000000)⟩, ⟨234, true, (60383/200000)⟩, ⟨69, true, (204779/500000)⟩, ⟨15, true, (789/2500)⟩, ⟨39, true, (141759/250000)⟩, ⟨34, true, (386619/1000000)⟩, ⟨457, true, (70491/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 37, [7, 49, 47], ⟨145, true, (163491/500000)⟩⟩, ⟨.polynomial 38, [7, 56, 11, 59, 12], ⟨36, true, (144743/1000000)⟩⟩, ⟨.polynomial 39, [4, 35, 27, 2, 25], ⟨239, true, (71667/200000)⟩⟩, ⟨.polynomial 40, [5, 58, 11, 61, 14], ⟨236, true, (23199/200000)⟩⟩, ⟨.polynomial 41, [63, 59, 62, 38, 15], ⟨136, true, (143661/1000000)⟩⟩, ⟨.polynomial 50, [11, 36, 35, 62, 28], ⟨48, true, (145283/1000000)⟩⟩, ⟨.polynomial 5, [65, 57, 63, 5, 32], ⟨345, true, (37991/250000)⟩⟩, ⟨.polynomial 5, [66, 58, 64, 6, 46], ⟨148, true, (175411/1000000)⟩⟩]
def state54 : List Endpoint := [⟨148, true, (175411/1000000)⟩, ⟨345, true, (37991/250000)⟩, ⟨48, true, (145283/1000000)⟩, ⟨136, true, (143661/1000000)⟩, ⟨236, true, (23199/200000)⟩, ⟨239, true, (71667/200000)⟩, ⟨36, true, (144743/1000000)⟩, ⟨145, true, (163491/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 55, [65, 58, 8, 59, 47], ⟨489, true, (24531/250000)⟩⟩, ⟨.polynomial 43, [33, 8, 13, 68, 31], ⟨14, true, (10099/31250)⟩⟩, ⟨.polynomial 7, [0, 57, 14, 59, 46], ⟨17, true, (12977/100000)⟩⟩, ⟨.polynomial 56, [45, 3, 38, 60, 34], ⟨178, true, (27667/250000)⟩⟩, ⟨.polynomial 10, [17, 62, 76, 12, 52], ⟨359, true, (197979/1000000)⟩⟩, ⟨.polynomial 59, [61, 23, 75, 14, 7, 68, 28], ⟨46, true, (149103/1000000)⟩⟩, ⟨.polynomial 16, [59, 73, 66, 13, 1, 63, 49], ⟨357, true, (108403/500000)⟩⟩, ⟨.polynomial 17, [81, 64, 19, 16, 39, 22, 37], ⟨47, true, (7709/31250)⟩⟩]
def state55 : List Endpoint := [⟨47, true, (7709/31250)⟩, ⟨357, true, (108403/500000)⟩, ⟨46, true, (149103/1000000)⟩, ⟨359, true, (197979/1000000)⟩, ⟨178, true, (27667/250000)⟩, ⟨17, true, (12977/100000)⟩, ⟨14, true, (10099/31250)⟩, ⟨489, true, (24531/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [17, 62, 68, 15, 16, 63, 38], ⟨479, true, (118749/1000000)⟩⟩, ⟨.polynomial 57, [73, 79, 21, 71, 41, 45, 59], ⟨168, true, (37537/250000)⟩⟩, ⟨.polynomial 46, [16, 4, 76], ⟨34, true, (193423/500000)⟩⟩, ⟨.polynomial 21, [3, 80, 2], ⟨49, true, (458437/1000000)⟩⟩, ⟨.polynomial 22, [85, 9, 67], ⟨15, true, (31577/100000)⟩⟩, ⟨.polynomial 47, [17, 81, 79], ⟨234, true, (60399/200000)⟩⟩, ⟨.polynomial 29, [0], ⟨123, true, (60399/200000)⟩⟩, ⟨.polynomial 30, [2], ⟨13, true, (31577/100000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (31577/100000)⟩, ⟨123, true, (60399/200000)⟩, ⟨234, true, (60399/200000)⟩, ⟨15, true, (31577/100000)⟩, ⟨49, true, (458437/1000000)⟩, ⟨34, true, (193423/500000)⟩, ⟨168, true, (37537/250000)⟩, ⟨479, true, (118749/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨13, true, (31577/100000)⟩, ⟨123, true, (60399/200000)⟩, ⟨234, true, (60399/200000)⟩, ⟨15, true, (31577/100000)⟩, ⟨49, true, (458437/1000000)⟩, ⟨34, true, (193423/500000)⟩, ⟨168, true, (37537/250000)⟩, ⟨479, true, (118749/1000000)⟩, ⟨47, true, (7709/31250)⟩, ⟨357, true, (108403/500000)⟩, ⟨46, true, (149103/1000000)⟩, ⟨178, true, (27667/250000)⟩, ⟨17, true, (12977/100000)⟩, ⟨14, true, (10099/31250)⟩, ⟨489, true, (24531/250000)⟩, ⟨148, true, (175411/1000000)⟩, ⟨345, true, (37991/250000)⟩, ⟨136, true, (143661/1000000)⟩, ⟨239, true, (71667/200000)⟩, ⟨36, true, (144743/1000000)⟩, ⟨145, true, (163491/500000)⟩, ⟨349, true, (393233/1000000)⟩, ⟨347, true, (363637/1000000)⟩, ⟨69, true, (204779/500000)⟩, ⟨39, true, (141759/250000)⟩, ⟨457, true, (70491/500000)⟩, ⟨237, true, (39159/125000)⟩, ⟨37, true, (95259/250000)⟩, ⟨347, false, (493231/1000000)⟩, ⟨478, true, (114041/1000000)⟩, ⟨137, true, (219691/1000000)⟩, ⟨149, false, (228887/500000)⟩, ⟨145, false, (228887/500000)⟩, ⟨139, false, (1063307963/1562500000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (460839/1000000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 27, 29, 31, 32, 34, 35, 38, 58, 59, 60, 61, 62, 63, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 31, [20], ⟨134, false, (336509/500000)⟩⟩, ⟨.polynomial 58, [17], ⟨135, false, (212009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 49, 56, 21, 15, 53, 17], ⟨146, true, (261241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [39, 50, 57, 22, 11, 25, 32], ⟨467, true, (88899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [40, 51, 58, 23, 8, 25, 18], ⟨469, true, (207447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [41, 52, 59, 24, 17, 35, 16], ⟨167, true, (132039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 3, 23, 56, 39, 37], ⟨169, false, (107787/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [35, 3, 55, 57, 12, 34], ⟨36, true, (72393/500000)⟩⟩]
def state57 : List Endpoint := [⟨36, true, (72393/500000)⟩, ⟨169, false, (107787/200000)⟩, ⟨167, true, (132039/1000000)⟩, ⟨469, true, (207447/1000000)⟩, ⟨467, true, (88899/500000)⟩, ⟨146, true, (261241/1000000)⟩, ⟨135, false, (212009/250000)⟩, ⟨134, false, (336509/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [36, 4, 56, 58, 8, 21, 20], ⟨16, true, (58321/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [37, 5, 57, 59, 11, 35], ⟨236, true, (11601/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [8, 50, 40, 19, 59, 54, 25], ⟨478, true, (28517/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [45, 17, 58, 28, 27, 31, 55], ⟨456, true, (137367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [44, 52, 54, 37, 25, 15], ⟨17, true, (32451/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 53, 55, 38, 48, 12], ⟨347, false, (98637/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 52, 21, 56, 19, 14, 38], ⟨37, true, (47657/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 53, 22, 57, 25, 6, 38], ⟨67, true, (223853/1000000)⟩⟩]
def state58 : List Endpoint := [⟨67, true, (223853/1000000)⟩, ⟨37, true, (47657/125000)⟩, ⟨347, false, (98637/200000)⟩, ⟨17, true, (32451/250000)⟩, ⟨456, true, (137367/1000000)⟩, ⟨478, true, (28517/250000)⟩, ⟨236, true, (11601/100000)⟩, ⟨16, true, (58321/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [47, 54, 23, 58, 18, 17, 34], ⟨237, true, (1959/6250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 54, 55, 11, 37, 5, 60], ⟨457, true, (17629/125000)⟩⟩, ⟨.polynomial 48, [10, 28, 68], ⟨34, true, (386889/1000000)⟩⟩, ⟨.polynomial 0, [4, 72, 64], ⟨39, true, (70907/125000)⟩⟩, ⟨.polynomial 32, [77, 7, 60], ⟨15, true, (78951/250000)⟩⟩, ⟨.polynomial 33, [5, 74, 58], ⟨69, true, (409853/1000000)⟩⟩, ⟨.polynomial 49, [12, 74, 72], ⟨234, true, (30201/100000)⟩⟩, ⟨.polynomial 35, [73, 71, 19], ⟨347, true, (181899/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (181899/500000)⟩, ⟨234, true, (30201/100000)⟩, ⟨69, true, (409853/1000000)⟩, ⟨15, true, (78951/250000)⟩, ⟨39, true, (70907/125000)⟩, ⟨34, true, (386889/1000000)⟩, ⟨457, true, (17629/125000)⟩, ⟨237, true, (1959/6250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨347, true, (181899/500000)⟩, ⟨234, true, (30201/100000)⟩, ⟨69, true, (409853/1000000)⟩, ⟨15, true, (78951/250000)⟩, ⟨39, true, (70907/125000)⟩, ⟨34, true, (386889/1000000)⟩, ⟨457, true, (17629/125000)⟩, ⟨237, true, (1959/6250)⟩, ⟨37, true, (47657/125000)⟩, ⟨347, false, (98637/200000)⟩, ⟨478, true, (28517/250000)⟩, ⟨469, true, (207447/1000000)⟩, ⟨135, false, (212009/250000)⟩, ⟨13, true, (31577/100000)⟩, ⟨145, false, (228887/500000)⟩, ⟨38, false, (3066560620089/5500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (271113/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (539161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 19, 22, 24, 56, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 36, [27, 23, 11], ⟨349, true, (393447/1000000)⟩⟩, ⟨.polynomial 37, [7, 22, 20], ⟨145, true, (40879/125000)⟩⟩, ⟨.polynomial 38, [7, 27, 10, 29, 11], ⟨36, true, (144849/1000000)⟩⟩, ⟨.polynomial 40, [4, 28, 10, 30, 12], ⟨236, true, (23211/200000)⟩⟩, ⟨.polynomial 43, [17, 2, 7, 32, 16], ⟨14, true, (323693/1000000)⟩⟩, ⟨.polynomial 7, [0, 24, 8, 26, 19], ⟨17, true, (64959/500000)⟩⟩, ⟨.polynomial 17, [41, 27, 9, 6, 19, 12, 18], ⟨47, true, (247117/1000000)⟩⟩, ⟨.polynomial 51, [7, 25, 29, 5, 6, 26, 19], ⟨479, true, (118907/1000000)⟩⟩]
def state60 : List Endpoint := [⟨479, true, (118907/1000000)⟩, ⟨47, true, (247117/1000000)⟩, ⟨17, true, (64959/500000)⟩, ⟨14, true, (323693/1000000)⟩, ⟨236, true, (23211/200000)⟩, ⟨36, true, (144849/1000000)⟩, ⟨145, true, (40879/125000)⟩, ⟨349, true, (393447/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [5, 39, 32], ⟨38, true, (330849/1000000)⟩⟩, ⟨.polynomial 22, [43, 3, 28], ⟨15, true, (157959/500000)⟩⟩, ⟨.polynomial 47, [6, 39, 37], ⟨234, true, (60411/200000)⟩⟩, ⟨.polynomial 28, [32, 3, 28], ⟨149, true, (304907/1000000)⟩⟩, ⟨.polynomial 31, [10], ⟨134, false, (84121/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [28, 37, 44, 10, 6, 13, 23], ⟨467, true, (35583/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [23, 0, 39, 41, 3, 21], ⟨236, true, (3627/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [29, 34, 36, 21, 10, 5], ⟨17, true, (129941/1000000)⟩⟩]
def state61 : List Endpoint := [⟨17, true, (129941/1000000)⟩, ⟨236, true, (3627/31250)⟩, ⟨467, true, (35583/200000)⟩, ⟨134, false, (84121/125000)⟩, ⟨149, true, (304907/1000000)⟩, ⟨234, true, (60411/200000)⟩, ⟨15, true, (157959/500000)⟩, ⟨38, true, (330849/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-330849/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-70907/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((84121/125000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-304907/1000000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-3627/31250),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-409853/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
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
def factor30 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-129941/1000000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (330849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((330849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (70907/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((70907/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (84121/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((84121/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (304907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((304907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (3627/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((3627/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (409853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((409853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := hb (⟨17, true, (129941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((129941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((136669/1000000),(20711/50000)), ((17081/125000),(41687/125000)), ((288287/500000),(809131/1000000)), ((288909/500000),(748473/1000000)), ((114031/200000),(809131/1000000)), ((288909/500000),(408623/500000)), ((479587/1000000),(798319/1000000)), ((170563/1000000),(423053/1000000)), ((190679/1000000),(25437/50000)), ((132631/200000),(205583/250000)), ((844869/1000000),1), ((261229/1000000),(528837/1000000)), ((17081/125000),(494363/1000000)), ((437531/500000),1)]

def box0 : Box := [((63983/500000),(227023/500000)), ((124981/1000000),(406057/1000000)), ((571841/1000000),(209447/250000)), ((271113/500000),(79887/100000)), ((539161/1000000),(851687/1000000)), ((271113/500000),(34883/40000)), ((448661/1000000),(832451/1000000)), ((27473/200000),(6259/12500)), ((178699/1000000),(110263/200000)), ((632161/1000000),(853009/1000000)), ((809139/1000000),1), ((56387/250000),(31657/55000)), ((124981/1000000),(265873/500000)), ((4183/5000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63983/500000)⟩, ⟨1,1,true,(124981/1000000)⟩, ⟨2,11,true,(56387/250000)⟩, ⟨3,2,true,(571841/1000000)⟩, ⟨4,12,false,(265873/500000)⟩, ⟨5,12,true,(124981/1000000)⟩, ⟨6,2,false,(209447/250000)⟩, ⟨6,10,true,(809139/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63983/500000),(227023/500000)), ((124981/1000000),(406057/1000000)), ((571841/1000000),(209447/250000)), ((271113/500000),(38543/50000)), ((539161/1000000),(851687/1000000)), ((271113/500000),(54293/62500)), ((448661/1000000),(82251/100000)), ((81413/500000),(6259/12500)), ((178699/1000000),(110263/200000)), ((317613/500000),(422247/500000)), ((809139/1000000),1), ((56387/250000),(31657/55000)), ((124981/1000000),(265873/500000)), ((847133/1000000),1)]
def cutGroup1 : List Cut := [⟨7,3,false,(38543/50000)⟩, ⟨8,5,false,(54293/62500)⟩, ⟨8,13,true,(847133/1000000)⟩, ⟨9,7,true,(81413/500000)⟩, ⟨10,6,false,(51841/62500)⟩, ⟨11,6,false,(82251/100000)⟩, ⟨12,9,false,(422247/500000)⟩, ⟨13,9,true,(317613/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((13047/100000),(227023/500000)), ((124981/1000000),(406057/1000000)), ((571841/1000000),(51841/62500)), ((271113/500000),(38543/50000)), ((539161/1000000),(209447/250000)), ((271113/500000),(54293/62500)), ((116767/250000),(82251/100000)), ((81413/500000),(234021/500000)), ((44837/250000),(550383/1000000)), ((317613/500000),(422247/500000)), ((809139/1000000),1), ((56387/250000),(553651/1000000)), ((124981/1000000),(265873/500000)), ((847133/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(234021/500000)⟩, ⟨15,8,true,(44837/250000)⟩, ⟨16,6,true,(116767/250000)⟩, ⟨17,8,false,(550383/1000000)⟩, ⟨18,4,false,(209447/250000)⟩, ⟨19,0,true,(13047/100000)⟩, ⟨20,2,false,(51841/62500)⟩, ⟨20,11,false,(553651/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((13047/100000),(438613/1000000)), ((63049/500000),(183817/500000)), ((571841/1000000),(51841/62500)), ((557803/1000000),(38543/50000)), ((271113/500000),(51841/62500)), ((271113/500000),(867987/1000000)), ((116767/250000),(82251/100000)), ((81413/500000),(234021/500000)), ((44837/250000),(550383/1000000)), ((317613/500000),(422247/500000)), ((809139/1000000),1), ((56387/250000),(553651/1000000)), ((63049/500000),(265873/500000)), ((847133/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(51841/62500)⟩, ⟨22,5,false,(867987/1000000)⟩, ⟨23,12,true,(63049/500000)⟩, ⟨24,1,true,(63049/500000)⟩, ⟨25,4,true,(271113/500000)⟩, ⟨26,0,false,(438613/1000000)⟩, ⟨27,1,false,(183817/500000)⟩, ⟨27,3,true,(557803/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((66111/500000),(438613/1000000)), ((126399/1000000),(183817/500000)), ((286333/500000),(51841/62500)), ((557803/1000000),(38543/50000)), ((271113/500000),(51841/62500)), ((557803/1000000),(867987/1000000)), ((116767/250000),(82251/100000)), ((81413/500000),(234021/500000)), ((44837/250000),(54773/100000)), ((317613/500000),(422247/500000)), ((809139/1000000),1), ((125081/500000),(553651/1000000)), ((126399/1000000),(253973/500000)), ((847133/1000000),1)]
def cutGroup4 : List Cut := [⟨28,8,false,(54773/100000)⟩, ⟨29,5,true,(557803/1000000)⟩, ⟨0,0,true,(66111/500000)⟩, ⟨1,1,true,(126399/1000000)⟩, ⟨2,11,true,(125081/500000)⟩, ⟨3,2,true,(286333/500000)⟩, ⟨4,12,false,(253973/500000)⟩, ⟨5,12,true,(126399/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66111/500000),(438613/1000000)), ((126399/1000000),(183817/500000)), ((286333/500000),(410697/500000)), ((557803/1000000),(758907/1000000)), ((271113/500000),(51841/62500)), ((557803/1000000),(418409/500000)), ((116767/250000),(408599/500000)), ((166999/1000000),(234021/500000)), ((44837/250000),(54773/100000)), ((317613/500000),(422247/500000)), ((83199/100000),1), ((125081/500000),(34577/62500)), ((126399/1000000),(253973/500000)), ((86271/100000),1)]
def cutGroup5 : List Cut := [⟨6,2,false,(410697/500000)⟩, ⟨6,10,true,(83199/100000)⟩, ⟨6,11,false,(34577/62500)⟩, ⟨7,3,false,(758907/1000000)⟩, ⟨8,5,false,(418409/500000)⟩, ⟨8,13,true,(86271/100000)⟩, ⟨9,7,true,(166999/1000000)⟩, ⟨10,6,false,(408599/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66111/500000),(438613/1000000)), ((126399/1000000),(183817/500000)), ((286333/500000),(410697/500000)), ((557803/1000000),(758907/1000000)), ((271113/500000),(51841/62500)), ((557803/1000000),(418409/500000)), ((477367/1000000),(404501/500000)), ((166999/1000000),(438341/1000000)), ((184419/1000000),(262201/500000)), ((650803/1000000),(416487/500000)), ((83199/100000),1), ((125081/500000),(34577/62500)), ((126399/1000000),(253973/500000)), ((86271/100000),1)]
def cutGroup6 : List Cut := [⟨11,6,false,(404501/500000)⟩, ⟨30,8,true,(184419/1000000)⟩, ⟨12,9,false,(416487/500000)⟩, ⟨31,8,false,(539561/1000000)⟩, ⟨13,9,true,(650803/1000000)⟩, ⟨14,7,false,(438341/1000000)⟩, ⟨16,6,true,(477367/1000000)⟩, ⟨17,8,false,(262201/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((133813/1000000),(438613/1000000)), ((132289/1000000),(183817/500000)), ((286333/500000),(408599/500000)), ((557803/1000000),(758907/1000000)), ((557803/1000000),(408599/500000)), ((557803/1000000),(418409/500000)), ((477367/1000000),(404501/500000)), ((166999/1000000),(438341/1000000)), ((184419/1000000),(262201/500000)), ((650803/1000000),(416487/500000)), ((83199/100000),1), ((125081/500000),(541279/1000000)), ((132289/1000000),(253973/500000)), ((86271/100000),1)]
def cutGroup7 : List Cut := [⟨18,4,false,(410697/500000)⟩, ⟨19,0,true,(133813/1000000)⟩, ⟨20,2,false,(408599/500000)⟩, ⟨20,11,false,(541279/1000000)⟩, ⟨21,4,false,(408599/500000)⟩, ⟨23,12,true,(132289/1000000)⟩, ⟨24,1,true,(132289/1000000)⟩, ⟨25,4,true,(557803/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((16973/125000),(212073/500000)), ((132661/1000000),(174051/500000)), ((288287/500000),(408599/500000)), ((114031/200000),(758907/1000000)), ((557803/1000000),(408599/500000)), ((114031/200000),(418409/500000)), ((477367/1000000),(404501/500000)), ((166999/1000000),(438341/1000000)), ((184419/1000000),(262201/500000)), ((650803/1000000),(416487/500000)), ((83199/100000),1), ((261229/1000000),(541279/1000000)), ((132289/1000000),(253973/500000)), ((86271/100000),1)]
def cutGroup8 : List Cut := [⟨26,0,false,(212073/500000)⟩, ⟨27,1,false,(174051/500000)⟩, ⟨27,3,true,(114031/200000)⟩, ⟨29,5,true,(114031/200000)⟩, ⟨0,0,true,(16973/125000)⟩, ⟨1,1,true,(132661/1000000)⟩, ⟨2,11,true,(261229/1000000)⟩, ⟨3,2,true,(288287/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((16973/125000),(212073/500000)), ((132661/1000000),(174051/500000)), ((288287/500000),(813133/1000000)), ((114031/200000),(748473/1000000)), ((557803/1000000),(408599/500000)), ((114031/200000),(408623/500000)), ((477367/1000000),(404501/500000)), ((166999/1000000),(438341/1000000)), ((184419/1000000),(262201/500000)), ((650803/1000000),(416487/500000)), ((844869/1000000),1), ((261229/1000000),(539271/1000000)), ((132661/1000000),(494363/1000000)), ((437531/500000),1)]
def cutGroup9 : List Cut := [⟨4,12,false,(494363/1000000)⟩, ⟨5,12,true,(132661/1000000)⟩, ⟨6,2,false,(813133/1000000)⟩, ⟨6,10,true,(844869/1000000)⟩, ⟨6,11,false,(539271/1000000)⟩, ⟨7,3,false,(748473/1000000)⟩, ⟨8,5,false,(408623/500000)⟩, ⟨8,13,true,(437531/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16973/125000),(212073/500000)), ((132661/1000000),(174051/500000)), ((288287/500000),(813133/1000000)), ((114031/200000),(748473/1000000)), ((557803/1000000),(408599/500000)), ((114031/200000),(408623/500000)), ((479587/1000000),(798319/1000000)), ((170563/1000000),(423053/1000000)), ((190679/1000000),(517759/1000000)), ((132631/200000),(205583/250000)), ((844869/1000000),1), ((261229/1000000),(539271/1000000)), ((132661/1000000),(494363/1000000)), ((437531/500000),1)]
def cutGroup10 : List Cut := [⟨9,7,true,(170563/1000000)⟩, ⟨11,6,false,(798319/1000000)⟩, ⟨30,8,true,(190679/1000000)⟩, ⟨12,9,false,(205583/250000)⟩, ⟨31,8,false,(517759/1000000)⟩, ⟨13,9,true,(132631/200000)⟩, ⟨14,7,false,(423053/1000000)⟩, ⟨16,6,true,(479587/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((136669/1000000),(212073/500000)), ((17081/125000),(174051/500000)), ((288287/500000),(809131/1000000)), ((114031/200000),(748473/1000000)), ((557803/1000000),(809131/1000000)), ((114031/200000),(408623/500000)), ((479587/1000000),(798319/1000000)), ((170563/1000000),(423053/1000000)), ((190679/1000000),(25437/50000)), ((132631/200000),(205583/250000)), ((844869/1000000),1), ((261229/1000000),(528837/1000000)), ((17081/125000),(494363/1000000)), ((437531/500000),1)]
def cutGroup11 : List Cut := [⟨17,8,false,(25437/50000)⟩, ⟨18,4,false,(813133/1000000)⟩, ⟨19,0,true,(136669/1000000)⟩, ⟨20,2,false,(809131/1000000)⟩, ⟨20,11,false,(528837/1000000)⟩, ⟨21,4,false,(809131/1000000)⟩, ⟨23,12,true,(17081/125000)⟩, ⟨24,1,true,(17081/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,4,true,(114031/200000)⟩, ⟨26,0,false,(20711/50000)⟩, ⟨27,1,false,(41687/125000)⟩, ⟨27,3,true,(288909/500000)⟩, ⟨29,5,true,(288909/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1504095073/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22251250407/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-3944356439/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-212546030299/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-30401442387/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-73508845011/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((11025562731/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((16921933083/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-70648043843/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-52221458949/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-59783415691/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-246444050587/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-15638862723/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-138203377469/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2033673859/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((5032764143/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-77744362597/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (1,6,8) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨148, false, (497912824263/1000000000000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨389, false, (328037573031/500000000000)⟩, ⟨139, false, (19601636993/31250000000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨135, false, (809131/1000000)⟩, ⟨349, false, (376349366499/500000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨345, false, (428230448187/1000000000000)⟩, ⟨125, false, (72220680121/100000000000)⟩, ⟨247, false, (339370946253/500000000000)⟩, ⟨234, false, (503335368459/1000000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨15, false, (550675948587/1000000000000)⟩, ⟨14, false, (680577/1000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨39, false, (47881998263/62500000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨34, false, (684674464143/1000000000000)⟩, ⟨25, false, (5305135297/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318841022621/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (285664048963/500000000000)⟩, ⟨349, true, (174450412551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (300147058533/1000000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨345, true, (190869/1000000)⟩, ⟨125, true, (193568073863/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (288909/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (402167194993/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (315325535857/1000000000000)⟩, ⟨37, true, (22251250407/100000000000)⟩, ⟨35, true, (28695756091/50000000000)⟩, ⟨34, true, (195512021763/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (24618891069/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (578691887807/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((578691887807/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (678343974159/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((678343974159/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (211091/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((211091/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (497912824263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((497912824263/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (248459032217/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((248459032217/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (211091/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((211091/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (328037573031/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((328037573031/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (19601636993/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((19601636993/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (325478434617/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((325478434617/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (426820604703/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((426820604703/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (809131/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((809131/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (376349366499/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((376349366499/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (25788972243/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((25788972243/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (428230448187/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((428230448187/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (72220680121/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((72220680121/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (339370946253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((339370946253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (503335368459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((503335368459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (2644719141/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((2644719141/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (550675948587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((550675948587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (680577/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((680577/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (122361538381/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((122361538381/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (47881998263/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((47881998263/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (506960167827/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((506960167827/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (809131/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((809131/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (684674464143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((684674464143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (5305135297/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((5305135297/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (318841022621/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-318841022621/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (285664048963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-285664048963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (174450412551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-174450412551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (300147058533/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-300147058533/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (288909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-288909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (190869/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-190869/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (193568073863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-193568073863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (288909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-288909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (402167194993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-402167194993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (315325535857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-315325535857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (22251250407/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22251250407/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (28695756091/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-28695756091/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (195512021763/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-195512021763/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (24618891069/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-24618891069/125000000000))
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
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (1,[36, 349]), (-1,[39, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(1,[46, 138]), (-1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (7,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,0,1,6,8⟩
def clause : Clause := [[(-1,[14, 468]), (-1,[46, 148]), (1,[48, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 4 1 6 8
def clause : Clause := [[(1,[146, 789]), (-1,[168, 479]), (-1,[468, 179]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 1 7 4 5 6 8
def clause : Clause := [[(1,[456, 178]), (-1,[568, 147]), (-1,[468, 157]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,5,1,6,8⟩
def clause : Clause := [[(-1,[145, 468]), (1,[456, 148]), (-1,[458, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (-1,[136, 468]), (1,[368, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(1,[457, 179]), (-1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(1,[134, 467]), (-1,[346, 147]), (-1,[347, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [[(-1,[14, 168]), (-1,[16, 148]), (1,[18, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [[(1,[146, 189]), (-1,[148, 169]), (-1,[149, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨8,0,4,1,6⟩
def clause : Clause := [[(1,[48, 168]), (-1,[18, 468]), (-1,[68, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (-1,[68, 189]), (1,[89, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 7 4 1 6 8
def clause : Clause := [[(1,[146, 78]), (-1,[168, 47]), (-1,[468, 17]), (-1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 8 3 4 7 9
def clause : Clause := [[(1,[347, 89]), (-1,[479, 38]), (-1,[379, 48]), (-1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 8 4 6 7 9
def clause : Clause := [[(1,[467, 89]), (-1,[679, 48]), (-1,[479, 68]), (-1,[469, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 7 4 1 6 8
def clause : Clause := [[(1,[146, 378]), (-1,[168, 347]), (-1,[468, 137]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.2
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 54, 39], ⟨39, true, (6383/15625)⟩⟩, ⟨.polynomial 0, [22, 55, 40], ⟨37, false, (36257/62500)⟩⟩, ⟨.polynomial 1, [7, 37, 34], ⟨457, false, (118091/500000)⟩⟩, ⟨.polynomial 2, [69, 62, 67, 65, 28], ⟨13, true, (149517/1000000)⟩⟩, ⟨.polynomial 3, [67, 44, 3, 51, 15], ⟨36, true, (98787/1000000)⟩⟩, ⟨.polynomial 4, [68, 42, 65, 50, 18], ⟨48, true, (153399/1000000)⟩⟩, ⟨.polynomial 5, [54, 43, 51, 44, 19], ⟨148, true, (186077/1000000)⟩⟩, ⟨.polynomial 6, [44, 41, 43, 0, 12], ⟨489, true, (102449/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (102449/1000000)⟩, ⟨148, true, (186077/1000000)⟩, ⟨48, true, (153399/1000000)⟩, ⟨36, true, (98787/1000000)⟩, ⟨13, true, (149517/1000000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨39, true, (6383/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [70, 44, 64, 57, 28], ⟨359, true, (174281/1000000)⟩⟩, ⟨.polynomial 8, [66, 45, 65, 46, 29], ⟨589, true, (103543/1000000)⟩⟩, ⟨.polynomial 9, [74, 48, 69, 62, 24], ⟨14, true, (259147/1000000)⟩⟩, ⟨.polynomial 10, [0, 43, 70, 46, 16], ⟨17, true, (23709/200000)⟩⟩, ⟨.polynomial 11, [64, 44, 62, 47, 17], ⟨127, true, (53141/250000)⟩⟩, ⟨.polynomial 12, [61, 45, 56, 48, 18], ⟨137, true, (126569/500000)⟩⟩, ⟨.polynomial 13, [49, 45, 7, 46, 19], ⟨178, true, (4449/40000)⟩⟩, ⟨.polynomial 14, [67, 57, 50, 68, 2, 62, 30], ⟨136, true, (121039/1000000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (121039/1000000)⟩, ⟨178, true, (4449/40000)⟩, ⟨137, true, (126569/500000)⟩, ⟨127, true, (53141/250000)⟩, ⟨17, true, (23709/200000)⟩, ⟨14, true, (259147/1000000)⟩, ⟨589, true, (103543/1000000)⟩, ⟨359, true, (174281/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [49, 15, 71, 60, 10, 56, 22], ⟨46, true, (129109/1000000)⟩⟩, ⟨.polynomial 16, [55, 56, 49, 61, 52, 8, 24], ⟨457, true, (14867/125000)⟩⟩, ⟨.polynomial 17, [47, 66, 57, 56, 9, 53, 20], ⟨357, true, (113567/500000)⟩⟩, ⟨.polynomial 18, [45, 57, 9, 54, 48, 12, 21], ⟨578, true, (125257/1000000)⟩⟩, ⟨.polynomial 19, [82, 55, 79, 66, 16, 2, 30], ⟨47, true, (191437/1000000)⟩⟩, ⟨.polynomial 20, [86, 53, 73, 79, 85, 3, 40], ⟨257, true, (122123/1000000)⟩⟩, ⟨.polynomial 21, [71, 77, 82, 63, 84, 55, 46], ⟨568, true, (18339/125000)⟩⟩, ⟨.polynomial 22, [71, 78, 12, 64, 19, 56, 47], ⟨168, true, (66997/500000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (66997/500000)⟩, ⟨568, true, (18339/125000)⟩, ⟨257, true, (122123/1000000)⟩, ⟨47, true, (191437/1000000)⟩, ⟨578, true, (125257/1000000)⟩, ⟨357, true, (113567/500000)⟩, ⟨457, true, (14867/125000)⟩, ⟨46, true, (129109/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 52, 62, 63, 72, 53, 34], ⟨479, true, (120419/1000000)⟩⟩, ⟨.polynomial 24, [4, 79, 0], ⟨49, true, (50607/125000)⟩⟩, ⟨.polynomial 25, [84, 14, 58], ⟨15, true, (60909/200000)⟩⟩, ⟨.polynomial 26, [8, 13, 59], ⟨135, true, (71659/125000)⟩⟩, ⟨.polynomial 27, [10, 63, 60], ⟨145, true, (38117/125000)⟩⟩, ⟨.polynomial 28, [64, 4, 57], ⟨149, true, (306419/1000000)⟩⟩, ⟨.polynomial 29, [62, 10, 15], ⟨158, true, (164741/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (60909/200000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (60909/200000)⟩, ⟨158, true, (164741/500000)⟩, ⟨149, true, (306419/1000000)⟩, ⟨145, true, (38117/125000)⟩, ⟨135, true, (71659/125000)⟩, ⟨15, true, (60909/200000)⟩, ⟨49, true, (50607/125000)⟩, ⟨479, true, (120419/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [3], ⟨134, false, (86883/125000)⟩⟩, ⟨.polynomial 32, [5], ⟨345, false, (53341/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [56, 75, 89, 29, 94, 83, 71], ⟨456, true, (75869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 76, 90, 30, 24, 83, 28], ⟨146, true, (16959/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 77, 91, 31, 10, 80, 28], ⟨469, true, (40627/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [59, 78, 92, 32, 93, 28, 27], ⟨569, true, (74353/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 70, 26, 96, 21, 3, 2], ⟨467, true, (158001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [55, 86, 90, 92, 26, 25, 74], ⟨167, true, (144679/1000000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (144679/1000000)⟩, ⟨467, true, (158001/1000000)⟩, ⟨569, true, (74353/500000)⟩, ⟨469, true, (40627/200000)⟩, ⟨146, true, (16959/62500)⟩, ⟨456, true, (75869/500000)⟩, ⟨345, false, (53341/125000)⟩, ⟨134, false, (86883/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (144679/1000000)⟩, ⟨467, true, (158001/1000000)⟩, ⟨569, true, (74353/500000)⟩, ⟨469, true, (40627/200000)⟩, ⟨146, true, (16959/62500)⟩, ⟨456, true, (75869/500000)⟩, ⟨345, false, (53341/125000)⟩, ⟨134, false, (86883/125000)⟩, ⟨13, true, (60909/200000)⟩, ⟨158, true, (164741/500000)⟩, ⟨149, true, (306419/1000000)⟩, ⟨145, true, (38117/125000)⟩, ⟨135, true, (71659/125000)⟩, ⟨15, true, (60909/200000)⟩, ⟨168, true, (66997/500000)⟩, ⟨568, true, (18339/125000)⟩, ⟨257, true, (122123/1000000)⟩, ⟨357, true, (113567/500000)⟩, ⟨136, true, (121039/1000000)⟩, ⟨137, true, (126569/500000)⟩, ⟨127, true, (53141/250000)⟩, ⟨589, true, (103543/1000000)⟩, ⟨148, true, (186077/1000000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨148, false, (497912824263/1000000000000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨139, false, (19601636993/31250000000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨135, false, (809131/1000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨125, false, (72220680121/100000000000)⟩, ⟨234, false, (503335368459/1000000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨14, false, (680577/1000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨34, false, (684674464143/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨345, true, (190869/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (315325535857/1000000000000)⟩, ⟨35, true, (28695756091/50000000000)⟩, ⟨34, true, (195512021763/500000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 21, 24, 26, 27, 30, 33, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 52, 54, 56, 57, 59, 60, 62, 63, 64, 67, 68, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 85, 87, 88, 89, 94, 95, 96, 98, 100, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [36, 48, 20, 16, 37, 6, 7], ⟨347, false, (591397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 5, 19, 59, 32, 28], ⟨169, false, (101523/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [1, 3, 58, 60, 61, 21], ⟨136, true, (130671/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [37, 51, 22, 20, 11, 16], ⟨17, true, (130281/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 52, 23, 21, 61, 56, 26], ⟨478, true, (119127/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [36, 50, 58, 24, 65, 16, 56], ⟨457, true, (138933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 54, 56, 0, 73, 72, 14], ⟨37, true, (95733/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [37, 55, 57, 1, 47, 46], ⟨47, false, (128877/250000)⟩⟩]
def state5 : List Endpoint := [⟨47, false, (128877/250000)⟩, ⟨37, true, (95733/250000)⟩, ⟨457, true, (138933/1000000)⟩, ⟨478, true, (119127/1000000)⟩, ⟨17, true, (130281/1000000)⟩, ⟨136, true, (130671/1000000)⟩, ⟨169, false, (101523/200000)⟩, ⟨347, false, (591397/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [38, 56, 58, 2, 14, 15], ⟨347, false, (482843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [39, 57, 59, 3, 68, 21], ⟨137, true, (126783/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, true⟩, [40, 58, 60, 4, 45, 43, 42], ⟨378, false, (100727/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [41, 59, 61, 5, 40, 39], ⟨478, false, (2083/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [42, 60, 62, 6, 63, 39], ⟨479, false, (13481/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [43, 61, 63, 7, 65, 39], ⟨578, false, (359001/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [44, 62, 64, 8, 36, 23], ⟨178, true, (113569/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 59, 60, 15, 26, 20, 66], ⟨457, true, (14259/100000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (14259/100000)⟩, ⟨178, true, (113569/1000000)⟩, ⟨578, false, (359001/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨478, false, (2083/6250)⟩, ⟨378, false, (100727/200000)⟩, ⟨137, true, (126783/500000)⟩, ⟨347, false, (482843/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [14, 60, 61, 16, 25, 31, 37], ⟨578, true, (76423/500000)⟩⟩, ⟨.polynomial 33, [81, 13, 65], ⟨15, true, (316281/1000000)⟩⟩, ⟨.polynomial 34, [76, 74, 19], ⟨347, true, (344001/1000000)⟩⟩, ⟨.polynomial 35, [77, 73, 22], ⟨349, true, (77827/200000)⟩⟩, ⟨.polynomial 36, [37, 10, 68], ⟨135, true, (5737/10000)⟩⟩, ⟨.polynomial 37, [18, 76, 35], ⟨138, true, (71533/200000)⟩⟩, ⟨.polynomial 1, [6, 72, 70], ⟨145, true, (32859/100000)⟩⟩, ⟨.polynomial 38, [71, 6, 8], ⟨158, true, (71883/200000)⟩⟩]
def state7 : List Endpoint := [⟨158, true, (71883/200000)⟩, ⟨145, true, (32859/100000)⟩, ⟨138, true, (71533/200000)⟩, ⟨135, true, (5737/10000)⟩, ⟨349, true, (77827/200000)⟩, ⟨347, true, (344001/1000000)⟩, ⟨15, true, (316281/1000000)⟩, ⟨578, true, (76423/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [91, 80, 17, 82, 15], ⟨36, true, (149071/1000000)⟩⟩, ⟨.polynomial 40, [84, 81, 83, 15, 16], ⟨136, true, (40033/250000)⟩⟩, ⟨.polynomial 4, [93, 78, 91, 83, 32], ⟨48, true, (7697/50000)⟩⟩, ⟨.polynomial 5, [86, 79, 84, 4, 33], ⟨148, true, (9877/50000)⟩⟩, ⟨.polynomial 6, [80, 38, 79, 0, 58], ⟨489, true, (55507/500000)⟩⟩, ⟨.polynomial 41, [37, 6, 11, 88, 63], ⟨14, true, (349539/1000000)⟩⟩, ⟨.polynomial 10, [0, 78, 12, 80, 60], ⟨17, true, (146669/1000000)⟩⟩, ⟨.polynomial 12, [90, 79, 10, 81, 61], ⟨137, true, (253661/1000000)⟩⟩]
def state8 : List Endpoint := [⟨137, true, (253661/1000000)⟩, ⟨17, true, (146669/1000000)⟩, ⟨14, true, (349539/1000000)⟩, ⟨489, true, (55507/500000)⟩, ⟨148, true, (9877/50000)⟩, ⟨48, true, (7697/50000)⟩, ⟨136, true, (40033/250000)⟩, ⟨36, true, (149071/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨137, true, (253661/1000000)⟩, ⟨17, true, (146669/1000000)⟩, ⟨14, true, (349539/1000000)⟩, ⟨489, true, (55507/500000)⟩, ⟨148, true, (9877/50000)⟩, ⟨48, true, (7697/50000)⟩, ⟨136, true, (40033/250000)⟩, ⟨36, true, (149071/1000000)⟩, ⟨158, true, (71883/200000)⟩, ⟨145, true, (32859/100000)⟩, ⟨138, true, (71533/200000)⟩, ⟨135, true, (5737/10000)⟩, ⟨349, true, (77827/200000)⟩, ⟨347, true, (344001/1000000)⟩, ⟨457, true, (14259/100000)⟩, ⟨578, false, (359001/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨478, false, (2083/6250)⟩, ⟨378, false, (100727/200000)⟩, ⟨347, false, (482843/1000000)⟩, ⟨47, false, (128877/250000)⟩, ⟨37, true, (95733/250000)⟩, ⟨478, true, (119127/1000000)⟩, ⟨167, true, (144679/1000000)⟩, ⟨569, true, (74353/500000)⟩, ⟨146, true, (16959/62500)⟩, ⟨134, false, (86883/125000)⟩, ⟨13, true, (60909/200000)⟩, ⟨589, true, (103543/1000000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨139, false, (19601636993/31250000000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨135, false, (809131/1000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨34, false, (684674464143/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨345, true, (190869/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 23, 24, 25, 27, 32, 34, 36, 39, 40, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [52, 8, 4, 50, 35], ⟨178, true, (1917/15625)⟩⟩, ⟨.polynomial 42, [13, 49, 56, 54, 17], ⟨359, true, (103939/500000)⟩⟩, ⟨.polynomial 43, [64, 3, 11, 23, 63, 68, 41], ⟨47, true, (256521/1000000)⟩⟩, ⟨.polynomial 44, [54, 30, 67, 64, 8, 9, 40], ⟨46, true, (20491/125000)⟩⟩, ⟨.polynomial 17, [52, 65, 59, 13, 2, 56, 37], ⟨357, true, (245459/1000000)⟩⟩, ⟨.polynomial 45, [51, 14, 53, 30, 29, 57, 38], ⟨567, true, (164913/1000000)⟩⟩, ⟨.polynomial 46, [10, 1, 16, 20, 65, 56, 32], ⟨578, true, (155577/1000000)⟩⟩, ⟨.polynomial 22, [68, 71, 9, 64, 34, 58, 52], ⟨168, true, (16733/100000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (16733/100000)⟩, ⟨578, true, (155577/1000000)⟩, ⟨567, true, (164913/1000000)⟩, ⟨357, true, (245459/1000000)⟩, ⟨46, true, (20491/125000)⟩, ⟨47, true, (256521/1000000)⟩, ⟨359, true, (103939/500000)⟩, ⟨178, true, (1917/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [70, 0, 17, 65, 19, 59, 34], ⟨568, true, (41669/250000)⟩⟩, ⟨.polynomial 23, [71, 56, 18, 64, 70, 57, 48], ⟨479, true, (63059/500000)⟩⟩, ⟨.polynomial 48, [17, 6, 70], ⟨34, true, (405999/1000000)⟩⟩, ⟨.polynomial 24, [8, 74, 1], ⟨49, true, (475639/1000000)⟩⟩, ⟨.polynomial 25, [78, 13, 62], ⟨15, true, (332669/1000000)⟩⟩, ⟨.polynomial 26, [8, 13, 63], ⟨135, true, (14803/25000)⟩⟩, ⟨.polynomial 49, [64, 8, 37], ⟨156, true, (12581/31250)⟩⟩, ⟨.polynomial 29, [65, 8, 14], ⟨158, true, (74253/200000)⟩⟩]
def state10 : List Endpoint := [⟨158, true, (74253/200000)⟩, ⟨156, true, (12581/31250)⟩, ⟨135, true, (14803/25000)⟩, ⟨15, true, (332669/1000000)⟩, ⟨49, true, (475639/1000000)⟩, ⟨34, true, (405999/1000000)⟩, ⟨479, true, (63059/500000)⟩, ⟨568, true, (41669/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [3], ⟨13, true, (332669/1000000)⟩⟩, ⟨.polynomial 31, [26], ⟨134, false, (67141/100000)⟩⟩, ⟨.polynomial 32, [4], ⟨345, false, (10197/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 76, 83, 26, 21, 80, 23], ⟨146, true, (18449/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 77, 84, 27, 17, 33, 42], ⟨467, true, (185583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [64, 78, 85, 28, 9, 33, 24], ⟨469, true, (228923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [65, 79, 86, 29, 87, 20, 50], ⟨569, true, (154869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [5, 3, 29, 83, 59, 56], ⟨169, false, (24573/50000)⟩⟩]
def state11 : List Endpoint := [⟨169, false, (24573/50000)⟩, ⟨569, true, (154869/1000000)⟩, ⟨469, true, (228923/1000000)⟩, ⟨467, true, (185583/1000000)⟩, ⟨146, true, (18449/62500)⟩, ⟨345, false, (10197/25000)⟩, ⟨134, false, (67141/100000)⟩, ⟨13, true, (332669/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [43, 3, 82, 84, 13, 45], ⟨36, true, (30391/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [44, 4, 83, 85, 55, 45], ⟨67, false, (227967/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [45, 5, 84, 86, 87, 26], ⟨136, true, (3203/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [46, 6, 85, 87, 9, 79], ⟨146, false, (197429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [47, 7, 86, 88, 68, 45], ⟨468, false, (220287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 79, 29, 24, 88, 83, 33], ⟨478, true, (124713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [67, 22, 87, 3, 92, 39, 84], ⟨456, true, (30363/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 81, 83, 45, 20, 98, 14], ⟨37, true, (80393/200000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (80393/200000)⟩, ⟨456, true, (30363/200000)⟩, ⟨478, true, (124713/1000000)⟩, ⟨468, false, (220287/1000000)⟩, ⟨146, false, (197429/500000)⟩, ⟨136, true, (3203/20000)⟩, ⟨67, false, (227967/500000)⟩, ⟨36, true, (30391/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [67, 82, 84, 46, 34, 19], ⟨17, true, (150279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 83, 85, 47, 14, 15], ⟨347, false, (232729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [69, 84, 86, 48, 95, 20], ⟨137, true, (128859/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [70, 85, 87, 49, 15, 20], ⟨167, true, (38427/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [71, 86, 88, 50, 40, 20], ⟨178, true, (62649/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 83, 84, 1, 46, 6, 90], ⟨457, true, (14871/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [14, 84, 85, 2, 22, 29, 66], ⟨578, true, (166151/1000000)⟩⟩, ⟨.polynomial 50, [14, 35, 99], ⟨34, true, (408883/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (408883/1000000)⟩, ⟨578, true, (166151/1000000)⟩, ⟨457, true, (14871/100000)⟩, ⟨178, true, (62649/500000)⟩, ⟨167, true, (38427/250000)⟩, ⟨137, true, (128859/500000)⟩, ⟨347, false, (232729/500000)⟩, ⟨17, true, (150279/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (408883/1000000)⟩, ⟨578, true, (166151/1000000)⟩, ⟨457, true, (14871/100000)⟩, ⟨178, true, (62649/500000)⟩, ⟨167, true, (38427/250000)⟩, ⟨137, true, (128859/500000)⟩, ⟨347, false, (232729/500000)⟩, ⟨17, true, (150279/1000000)⟩, ⟨37, true, (80393/200000)⟩, ⟨478, true, (124713/1000000)⟩, ⟨468, false, (220287/1000000)⟩, ⟨146, false, (197429/500000)⟩, ⟨136, true, (3203/20000)⟩, ⟨67, false, (227967/500000)⟩, ⟨36, true, (30391/200000)⟩, ⟨569, true, (154869/1000000)⟩, ⟨469, true, (228923/1000000)⟩, ⟨467, true, (185583/1000000)⟩, ⟨146, true, (18449/62500)⟩, ⟨345, false, (10197/25000)⟩, ⟨134, false, (67141/100000)⟩, ⟨13, true, (332669/1000000)⟩, ⟨568, true, (41669/250000)⟩, ⟨168, true, (16733/100000)⟩, ⟨567, true, (164913/1000000)⟩, ⟨357, true, (245459/1000000)⟩, ⟨14, true, (349539/1000000)⟩, ⟨148, true, (9877/50000)⟩, ⟨578, false, (359001/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨378, false, (100727/200000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨139, false, (19601636993/31250000000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨135, false, (809131/1000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨345, true, (190869/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 31, 32, 34, 35, 42, 44, 55, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 51, [14, 65, 58], ⟨38, true, (67591/200000)⟩⟩, ⟨.polynomial 0, [9, 65, 57], ⟨39, true, (117593/200000)⟩⟩, ⟨.polynomial 33, [69, 9, 53], ⟨15, true, (336279/1000000)⟩⟩, ⟨.polynomial 34, [64, 62, 20], ⟨347, true, (371583/1000000)⟩⟩, ⟨.polynomial 34, [10, 65, 63], ⟨467, false, (139729/500000)⟩⟩, ⟨.polynomial 35, [66, 62, 21], ⟨349, true, (414923/1000000)⟩⟩, ⟨.polynomial 36, [31, 11, 57], ⟨135, true, (596177/1000000)⟩⟩, ⟨.polynomial 37, [19, 65, 30], ⟨138, true, (1314/3125)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (1314/3125)⟩, ⟨135, true, (596177/1000000)⟩, ⟨349, true, (414923/1000000)⟩, ⟨467, false, (139729/500000)⟩, ⟨347, true, (371583/1000000)⟩, ⟨15, true, (336279/1000000)⟩, ⟨39, true, (117593/200000)⟩, ⟨38, true, (67591/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [10, 61, 59], ⟨145, true, (33471/100000)⟩⟩, ⟨.polynomial 52, [60, 33, 13], ⟨156, true, (411621/1000000)⟩⟩, ⟨.polynomial 38, [61, 11, 13], ⟨158, true, (384449/1000000)⟩⟩, ⟨.polynomial 39, [11, 70, 19, 72, 17], ⟨36, true, (16201/100000)⟩⟩, ⟨.polynomial 53, [75, 4, 72, 5, 32], ⟨358, true, (202113/1000000)⟩⟩, ⟨.polynomial 40, [75, 72, 74, 18, 19], ⟨136, true, (83471/500000)⟩⟩, ⟨.polynomial 54, [14, 41, 40, 74, 34], ⟨48, true, (42179/250000)⟩⟩, ⟨.polynomial 5, [77, 70, 75, 6, 34], ⟨148, true, (208063/1000000)⟩⟩]
def state15 : List Endpoint := [⟨148, true, (208063/1000000)⟩, ⟨48, true, (42179/250000)⟩, ⟨136, true, (83471/500000)⟩, ⟨358, true, (202113/1000000)⟩, ⟨36, true, (16201/100000)⟩, ⟨158, true, (384449/1000000)⟩, ⟨156, true, (411621/1000000)⟩, ⟨145, true, (33471/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [76, 70, 10, 71, 35], ⟨489, true, (11581/100000)⟩⟩, ⟨.polynomial 56, [72, 67, 71, 6, 54], ⟨589, true, (52587/500000)⟩⟩, ⟨.polynomial 41, [39, 9, 15, 80, 59], ⟨14, true, (377757/1000000)⟩⟩, ⟨.polynomial 10, [0, 70, 16, 72, 56], ⟨17, true, (15729/100000)⟩⟩, ⟨.polynomial 12, [82, 71, 13, 73, 57], ⟨137, true, (64653/250000)⟩⟩, ⟨.polynomial 57, [0, 5, 13, 74, 41], ⟨178, true, (138383/1000000)⟩⟩, ⟨.polynomial 42, [16, 71, 78, 76, 51], ⟨359, true, (218997/1000000)⟩⟩, ⟨.polynomial 58, [75, 31, 88, 19, 8, 82, 53], ⟨46, true, (43499/250000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (43499/250000)⟩, ⟨359, true, (218997/1000000)⟩, ⟨178, true, (138383/1000000)⟩, ⟨137, true, (64653/250000)⟩, ⟨17, true, (15729/100000)⟩, ⟨14, true, (377757/1000000)⟩, ⟨589, true, (52587/500000)⟩, ⟨489, true, (11581/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 59, [92, 8, 11, 5, 23, 15, 44], ⟨58, true, (230021/500000)⟩⟩, ⟨.polynomial 17, [74, 87, 81, 16, 2, 78, 60], ⟨357, true, (249257/1000000)⟩⟩, ⟨.polynomial 45, [73, 17, 75, 44, 41, 79, 61], ⟨567, true, (17287/100000)⟩⟩, ⟨.polynomial 19, [95, 80, 24, 23, 48, 29, 68], ⟨47, true, (281537/1000000)⟩⟩, ⟨.polynomial 60, [24, 78, 84, 19, 22, 79, 69], ⟨479, true, (12887/100000)⟩⟩, ⟨.polynomial 61, [92, 52, 84, 15, 89, 19, 40], ⟨358, true, (3393/15625)⟩⟩, ⟨.polynomial 62, [23, 95, 27, 88, 51, 52, 76], ⟨168, true, (87851/500000)⟩⟩, ⟨.polynomial 47, [94, 0, 22, 89, 24, 83, 51], ⟨568, true, (17889/100000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (17889/100000)⟩, ⟨168, true, (87851/500000)⟩, ⟨358, true, (3393/15625)⟩, ⟨479, true, (12887/100000)⟩, ⟨47, true, (281537/1000000)⟩, ⟨567, true, (17287/100000)⟩, ⟨357, true, (249257/1000000)⟩, ⟨58, true, (230021/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [20, 8, 93], ⟨34, true, (214503/500000)⟩⟩, ⟨.polynomial 24, [5, 97, 4], ⟨49, true, (503407/1000000)⟩⟩, ⟨.polynomial 25, [101, 14, 85], ⟨15, true, (34329/100000)⟩⟩, ⟨.polynomial 26, [9, 14, 86], ⟨135, true, (600869/1000000)⟩⟩, ⟨.polynomial 63, [47, 46, 5], ⟨148, false, (439443/1000000)⟩⟩, ⟨.polynomial 64, [32, 50], ⟨47, false, (504149/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨13, true, (34329/100000)⟩⟩, ⟨.polynomial 31, [30], ⟨134, false, (66529/100000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (66529/100000)⟩, ⟨13, true, (34329/100000)⟩, ⟨47, false, (504149/1000000)⟩, ⟨148, false, (439443/1000000)⟩, ⟨135, true, (600869/1000000)⟩, ⟨15, true, (34329/100000)⟩, ⟨49, true, (503407/1000000)⟩, ⟨34, true, (214503/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨134, false, (66529/100000)⟩, ⟨13, true, (34329/100000)⟩, ⟨47, false, (504149/1000000)⟩, ⟨148, false, (439443/1000000)⟩, ⟨135, true, (600869/1000000)⟩, ⟨15, true, (34329/100000)⟩, ⟨49, true, (503407/1000000)⟩, ⟨34, true, (214503/500000)⟩, ⟨568, true, (17889/100000)⟩, ⟨168, true, (87851/500000)⟩, ⟨358, true, (3393/15625)⟩, ⟨479, true, (12887/100000)⟩, ⟨47, true, (281537/1000000)⟩, ⟨567, true, (17287/100000)⟩, ⟨357, true, (249257/1000000)⟩, ⟨58, true, (230021/500000)⟩, ⟨46, true, (43499/250000)⟩, ⟨359, true, (218997/1000000)⟩, ⟨178, true, (138383/1000000)⟩, ⟨137, true, (64653/250000)⟩, ⟨17, true, (15729/100000)⟩, ⟨14, true, (377757/1000000)⟩, ⟨589, true, (52587/500000)⟩, ⟨489, true, (11581/100000)⟩, ⟨148, true, (208063/1000000)⟩, ⟨136, true, (83471/500000)⟩, ⟨36, true, (16201/100000)⟩, ⟨145, true, (33471/100000)⟩, ⟨349, true, (414923/1000000)⟩, ⟨347, true, (371583/1000000)⟩, ⟨39, true, (117593/200000)⟩, ⟨457, true, (14871/100000)⟩, ⟨347, false, (232729/500000)⟩, ⟨37, true, (80393/200000)⟩, ⟨478, true, (124713/1000000)⟩, ⟨578, false, (359001/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨378, false, (100727/200000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨139, false, (19601636993/31250000000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨135, false, (809131/1000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨345, true, (190869/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 34, 36, 38, 42, 46, 48, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [4], ⟨345, false, (399131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 66, 73, 27, 22, 70, 25], ⟨146, true, (153511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 67, 74, 28, 14, 31, 36], ⟨467, true, (198769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 68, 75, 29, 9, 31, 26], ⟨469, true, (30223/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [56, 69, 76, 30, 77, 21, 26], ⟨569, true, (78971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 70, 77, 31, 25, 24, 23], ⟨167, true, (81953/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [6, 4, 31, 74, 51, 48], ⟨169, false, (30507/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [39, 4, 73, 75, 14, 40], ⟨36, true, (16603/100000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (16603/100000)⟩, ⟨169, false, (30507/62500)⟩, ⟨167, true, (81953/500000)⟩, ⟨569, true, (78971/500000)⟩, ⟨469, true, (30223/125000)⟩, ⟨467, true, (198769/1000000)⟩, ⟨146, true, (153511/500000)⟩, ⟨345, false, (399131/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [40, 5, 74, 76, 47, 10], ⟨67, false, (449027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [41, 6, 75, 77, 78, 28], ⟨136, true, (167121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [42, 7, 76, 78, 10, 70], ⟨146, false, (76171/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [43, 8, 77, 79, 58, 73, 46], ⟨568, false, (309409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 70, 31, 26, 79, 74, 36], ⟨478, true, (25689/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [59, 22, 78, 3, 83, 40, 75], ⟨456, true, (38487/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [58, 72, 74, 45, 35, 19], ⟨17, true, (31767/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [59, 73, 75, 46, 14, 15], ⟨347, false, (460107/1000000)⟩⟩]
def state20 : List Endpoint := [⟨347, false, (460107/1000000)⟩, ⟨17, true, (31767/200000)⟩, ⟨456, true, (38487/250000)⟩, ⟨478, true, (25689/200000)⟩, ⟨568, false, (309409/1000000)⟩, ⟨146, false, (76171/200000)⟩, ⟨136, true, (167121/1000000)⟩, ⟨67, false, (449027/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [60, 74, 76, 47, 85, 20], ⟨137, true, (129823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [61, 75, 77, 48, 60, 20], ⟨478, false, (30057/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [60, 73, 29, 78, 25, 19, 48], ⟨37, true, (416069/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 73, 74, 13, 46, 5, 80], ⟨457, true, (30133/200000)⟩⟩, ⟨.polynomial 50, [12, 36, 88], ⟨34, true, (216513/500000)⟩⟩, ⟨.polynomial 51, [13, 93, 86], ⟨38, true, (35203/100000)⟩⟩, ⟨.polynomial 0, [3, 93, 85], ⟨39, true, (602069/1000000)⟩⟩, ⟨.polynomial 33, [97, 8, 81], ⟨15, true, (68967/200000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (68967/200000)⟩, ⟨39, true, (602069/1000000)⟩, ⟨38, true, (35203/100000)⟩, ⟨34, true, (216513/500000)⟩, ⟨457, true, (30133/200000)⟩, ⟨37, true, (416069/1000000)⟩, ⟨478, false, (30057/100000)⟩, ⟨137, true, (129823/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [92, 90, 21], ⟨347, true, (384769/1000000)⟩⟩, ⟨.polynomial 34, [9, 93, 91], ⟨467, false, (274107/1000000)⟩⟩, ⟨.polynomial 35, [94, 90, 22], ⟨349, true, (53473/125000)⟩⟩, ⟨.polynomial 36, [41, 10, 85], ⟨135, true, (601903/1000000)⟩⟩, ⟨.polynomial 37, [18, 93, 37], ⟨138, true, (435823/1000000)⟩⟩, ⟨.polynomial 1, [9, 89, 87], ⟨145, true, (67333/200000)⟩⟩, ⟨.polynomial 52, [88, 43, 24], ⟨156, true, (26861/62500)⟩⟩, ⟨.polynomial 39, [10, 97, 12, 99, 15], ⟨36, true, (21453/125000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (21453/125000)⟩, ⟨156, true, (26861/62500)⟩, ⟨145, true, (67333/200000)⟩, ⟨138, true, (435823/1000000)⟩, ⟨135, true, (601903/1000000)⟩, ⟨349, true, (53473/125000)⟩, ⟨467, false, (274107/1000000)⟩, ⟨347, true, (384769/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨36, true, (21453/125000)⟩, ⟨156, true, (26861/62500)⟩, ⟨145, true, (67333/200000)⟩, ⟨138, true, (435823/1000000)⟩, ⟨135, true, (601903/1000000)⟩, ⟨349, true, (53473/125000)⟩, ⟨467, false, (274107/1000000)⟩, ⟨347, true, (384769/1000000)⟩, ⟨15, true, (68967/200000)⟩, ⟨39, true, (602069/1000000)⟩, ⟨38, true, (35203/100000)⟩, ⟨34, true, (216513/500000)⟩, ⟨457, true, (30133/200000)⟩, ⟨37, true, (416069/1000000)⟩, ⟨478, false, (30057/100000)⟩, ⟨137, true, (129823/500000)⟩, ⟨347, false, (460107/1000000)⟩, ⟨456, true, (38487/250000)⟩, ⟨478, true, (25689/200000)⟩, ⟨568, false, (309409/1000000)⟩, ⟨146, false, (76171/200000)⟩, ⟨67, false, (449027/1000000)⟩, ⟨569, true, (78971/500000)⟩, ⟨146, true, (153511/500000)⟩, ⟨345, false, (399131/1000000)⟩, ⟨134, false, (66529/100000)⟩, ⟨13, true, (34329/100000)⟩, ⟨148, false, (439443/1000000)⟩, ⟨568, true, (17889/100000)⟩, ⟨168, true, (87851/500000)⟩, ⟨358, true, (3393/15625)⟩, ⟨58, true, (230021/500000)⟩, ⟨14, true, (377757/1000000)⟩, ⟨148, true, (208063/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨378, false, (100727/200000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨139, false, (19601636993/31250000000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨135, false, (809131/1000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 27, 30, 31, 32, 33, 35, 40, 41, 42, 47, 53, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [67, 64, 66, 15, 16], ⟨136, true, (169273/1000000)⟩⟩, ⟨.polynomial 54, [12, 34, 33, 66, 26], ⟨48, true, (18823/100000)⟩⟩, ⟨.polynomial 5, [69, 62, 67, 4, 29], ⟨345, true, (193533/1000000)⟩⟩, ⟨.polynomial 5, [70, 63, 68, 5, 27], ⟨148, true, (5327/25000)⟩⟩, ⟨.polynomial 55, [69, 63, 9, 64, 28], ⟨489, true, (24269/200000)⟩⟩, ⟨.polynomial 8, [36, 64, 75, 65, 54], ⟨589, true, (5617/50000)⟩⟩, ⟨.polynomial 41, [32, 8, 14, 73, 52], ⟨14, true, (389091/1000000)⟩⟩, ⟨.polynomial 10, [0, 63, 15, 65, 49], ⟨17, true, (20209/125000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (20209/125000)⟩, ⟨14, true, (389091/1000000)⟩, ⟨589, true, (5617/50000)⟩, ⟨489, true, (24269/200000)⟩, ⟨148, true, (5327/25000)⟩, ⟨345, true, (193533/1000000)⟩, ⟨48, true, (18823/100000)⟩, ⟨136, true, (169273/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [75, 64, 12, 66, 50], ⟨137, true, (259873/1000000)⟩⟩, ⟨.polynomial 57, [0, 5, 12, 67, 34], ⟨178, true, (28831/200000)⟩⟩, ⟨.polynomial 65, [30, 29, 27, 39, 11], ⟨468, false, (52813/250000)⟩⟩, ⟨.polynomial 42, [16, 65, 72, 70, 45], ⟨359, true, (112271/500000)⟩⟩, ⟨.polynomial 58, [69, 25, 81, 19, 10, 76, 47], ⟨46, true, (91319/500000)⟩⟩, ⟨.polynomial 59, [85, 9, 43, 6, 23, 15, 38], ⟨58, true, (122239/250000)⟩⟩, ⟨.polynomial 17, [68, 81, 75, 16, 2, 72, 54], ⟨357, true, (250909/1000000)⟩⟩, ⟨.polynomial 45, [67, 17, 69, 38, 37, 73, 55], ⟨567, true, (88293/500000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (88293/500000)⟩, ⟨357, true, (250909/1000000)⟩, ⟨58, true, (122239/250000)⟩, ⟨46, true, (91319/500000)⟩, ⟨359, true, (112271/500000)⟩, ⟨468, false, (52813/250000)⟩, ⟨178, true, (28831/200000)⟩, ⟨137, true, (259873/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [88, 74, 24, 23, 42, 28, 62], ⟨47, true, (73467/250000)⟩⟩, ⟨.polynomial 60, [24, 72, 78, 19, 22, 73, 63], ⟨479, true, (16511/125000)⟩⟩, ⟨.polynomial 61, [15, 47, 78, 17, 83, 19, 38], ⟨358, true, (235563/1000000)⟩⟩, ⟨.polynomial 62, [23, 88, 27, 82, 45, 47, 70], ⟨168, true, (184713/1000000)⟩⟩, ⟨.polynomial 48, [20, 7, 86], ⟨34, true, (223631/500000)⟩⟩, ⟨.polynomial 24, [4, 89, 3], ⟨49, true, (129739/250000)⟩⟩, ⟨.polynomial 25, [93, 14, 78], ⟨15, true, (43459/125000)⟩⟩, ⟨.polynomial 26, [8, 14, 79], ⟨135, true, (301891/500000)⟩⟩]
def state25 : List Endpoint := [⟨135, true, (301891/500000)⟩, ⟨15, true, (43459/125000)⟩, ⟨49, true, (129739/250000)⟩, ⟨34, true, (223631/500000)⟩, ⟨168, true, (184713/1000000)⟩, ⟨358, true, (235563/1000000)⟩, ⟨479, true, (16511/125000)⟩, ⟨47, true, (73467/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 63, [44, 13, 4], ⟨148, false, (203697/500000)⟩⟩, ⟨.polynomial 64, [31, 46], ⟨47, false, (97709/200000)⟩⟩, ⟨.polynomial 30, [3], ⟨13, true, (43459/125000)⟩⟩, ⟨.polynomial 31, [29], ⟨134, false, (132667/200000)⟩⟩, ⟨.polynomial 32, [25], ⟨135, false, (806467/1000000)⟩⟩, ⟨.polynomial 32, [5], ⟨345, false, (198109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [80, 93, 99, 30, 23, 97, 26], ⟨146, true, (156139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [81, 94, 100, 31, 14, 38, 49], ⟨467, true, (51453/250000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (51453/250000)⟩, ⟨146, true, (156139/500000)⟩, ⟨345, false, (198109/500000)⟩, ⟨135, false, (806467/1000000)⟩, ⟨134, false, (132667/200000)⟩, ⟨13, true, (43459/125000)⟩, ⟨47, false, (97709/200000)⟩, ⟨148, false, (203697/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [82, 95, 101, 32, 10, 37, 27], ⟨469, true, (501/2000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [83, 96, 102, 33, 103, 21, 27], ⟨569, true, (20437/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [84, 97, 103, 34, 26, 25, 24], ⟨167, true, (42149/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [7, 4, 34, 101, 78, 75], ⟨169, false, (486981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [52, 4, 100, 102, 15, 49], ⟨36, true, (87251/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [53, 5, 101, 103, 74, 11], ⟨67, false, (111087/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [54, 6, 102, 104, 105, 29], ⟨136, true, (169319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [55, 7, 103, 105, 11, 97], ⟨146, false, (188191/500000)⟩⟩]
def state27 : List Endpoint := [⟨146, false, (188191/500000)⟩, ⟨136, true, (169319/1000000)⟩, ⟨67, false, (111087/250000)⟩, ⟨36, true, (87251/500000)⟩, ⟨169, false, (486981/1000000)⟩, ⟨167, true, (42149/250000)⟩, ⟨569, true, (20437/125000)⟩, ⟨469, true, (501/2000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨146, false, (188191/500000)⟩, ⟨136, true, (169319/1000000)⟩, ⟨67, false, (111087/250000)⟩, ⟨36, true, (87251/500000)⟩, ⟨169, false, (486981/1000000)⟩, ⟨167, true, (42149/250000)⟩, ⟨569, true, (20437/125000)⟩, ⟨469, true, (501/2000)⟩, ⟨467, true, (51453/250000)⟩, ⟨146, true, (156139/500000)⟩, ⟨345, false, (198109/500000)⟩, ⟨135, false, (806467/1000000)⟩, ⟨134, false, (132667/200000)⟩, ⟨13, true, (43459/125000)⟩, ⟨148, false, (203697/500000)⟩, ⟨135, true, (301891/500000)⟩, ⟨15, true, (43459/125000)⟩, ⟨34, true, (223631/500000)⟩, ⟨168, true, (184713/1000000)⟩, ⟨358, true, (235563/1000000)⟩, ⟨479, true, (16511/125000)⟩, ⟨567, true, (88293/500000)⟩, ⟨357, true, (250909/1000000)⟩, ⟨58, true, (122239/250000)⟩, ⟨46, true, (91319/500000)⟩, ⟨137, true, (259873/1000000)⟩, ⟨14, true, (389091/1000000)⟩, ⟨148, true, (5327/25000)⟩, ⟨345, true, (193533/1000000)⟩, ⟨145, true, (67333/200000)⟩, ⟨39, true, (602069/1000000)⟩, ⟨457, true, (30133/200000)⟩, ⟨478, false, (30057/100000)⟩, ⟨347, false, (460107/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨378, false, (100727/200000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨458, false, (248459032217/1000000000000)⟩, ⟨145, false, (211091/500000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 31, 33, 36, 37, 42, 49, 52, 54, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [33, 8, 62, 64, 45, 32], ⟨468, false, (98827/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [12, 55, 26, 23, 64, 59, 28], ⟨478, true, (130359/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [45, 20, 63, 3, 30, 31, 60], ⟨456, true, (78169/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [45, 57, 59, 34, 29, 19], ⟨17, true, (162297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [46, 58, 60, 35, 14, 16], ⟨347, false, (114593/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [47, 59, 61, 36, 70, 20], ⟨137, true, (260287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [48, 60, 62, 37, 47, 20], ⟨478, false, (282641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [47, 58, 27, 63, 24, 20, 37], ⟨37, true, (425649/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (425649/1000000)⟩, ⟨478, false, (282641/1000000)⟩, ⟨137, true, (260287/1000000)⟩, ⟨347, false, (114593/250000)⟩, ⟨17, true, (162297/1000000)⟩, ⟨456, true, (78169/500000)⟩, ⟨478, true, (130359/1000000)⟩, ⟨468, false, (98827/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 58, 59, 13, 37, 5, 65], ⟨457, true, (151629/1000000)⟩⟩, ⟨.polynomial 50, [12, 33, 73], ⟨34, true, (22507/50000)⟩⟩, ⟨.polynomial 51, [13, 77, 71], ⟨38, true, (180251/500000)⟩⟩, ⟨.polynomial 0, [3, 77, 70], ⟨39, true, (611649/1000000)⟩⟩, ⟨.polynomial 33, [81, 8, 66], ⟨15, true, (348297/1000000)⟩⟩, ⟨.polynomial 34, [77, 75, 21], ⟨347, true, (97953/250000)⟩⟩, ⟨.polynomial 34, [9, 78, 76], ⟨467, false, (68093/250000)⟩⟩, ⟨.polynomial 35, [79, 75, 22], ⟨349, true, (873/2000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (873/2000)⟩, ⟨467, false, (68093/250000)⟩, ⟨347, true, (97953/250000)⟩, ⟨15, true, (348297/1000000)⟩, ⟨39, true, (611649/1000000)⟩, ⟨38, true, (180251/500000)⟩, ⟨34, true, (22507/50000)⟩, ⟨457, true, (151629/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [38, 10, 70], ⟨135, true, (151049/250000)⟩⟩, ⟨.polynomial 37, [18, 78, 35], ⟨138, true, (55879/125000)⟩⟩, ⟨.polynomial 1, [9, 74, 72], ⟨145, true, (337629/1000000)⟩⟩, ⟨.polynomial 52, [73, 40, 24], ⟨156, true, (219091/500000)⟩⟩, ⟨.polynomial 39, [10, 82, 12, 84, 15], ⟨36, true, (17769/100000)⟩⟩, ⟨.polynomial 40, [86, 83, 85, 15, 16], ⟨136, true, (42511/250000)⟩⟩, ⟨.polynomial 66, [48, 77, 46, 49, 22], ⟨48, true, (12471/62500)⟩⟩, ⟨.polynomial 5, [88, 81, 86, 4, 37], ⟨345, true, (104489/500000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (104489/500000)⟩, ⟨48, true, (12471/62500)⟩, ⟨136, true, (42511/250000)⟩, ⟨36, true, (17769/100000)⟩, ⟨156, true, (219091/500000)⟩, ⟨145, true, (337629/1000000)⟩, ⟨138, true, (55879/125000)⟩, ⟨135, true, (151049/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 5, [89, 82, 87, 5, 34], ⟨148, true, (214873/1000000)⟩⟩, ⟨.polynomial 5, [35, 39, 88, 6, 90], ⟨458, false, (45003/200000)⟩⟩, ⟨.polynomial 55, [89, 83, 10, 84, 36], ⟨489, true, (124283/1000000)⟩⟩, ⟨.polynomial 8, [50, 84, 95, 85, 74], ⟨589, true, (23347/200000)⟩⟩, ⟨.polynomial 41, [41, 9, 15, 93, 39], ⟨14, true, (395101/1000000)⟩⟩, ⟨.polynomial 10, [0, 83, 16, 85, 71], ⟨17, true, (81879/500000)⟩⟩, ⟨.polynomial 12, [95, 84, 13, 86, 72], ⟨137, true, (130189/500000)⟩⟩, ⟨.polynomial 57, [0, 6, 13, 87, 43], ⟨178, true, (147017/1000000)⟩⟩]
def state31 : List Endpoint := [⟨178, true, (147017/1000000)⟩, ⟨137, true, (130189/500000)⟩, ⟨17, true, (81879/500000)⟩, ⟨14, true, (395101/1000000)⟩, ⟨589, true, (23347/200000)⟩, ⟨489, true, (124283/1000000)⟩, ⟨458, false, (45003/200000)⟩, ⟨148, true, (214873/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [29, 50, 87, 12, 32], ⟨568, true, (92497/500000)⟩⟩, ⟨.polynomial 42, [17, 85, 92, 90, 67], ⟨359, true, (2283/10000)⟩⟩, ⟨.polynomial 58, [89, 26, 101, 20, 11, 96, 69], ⟨46, true, (46949/250000)⟩⟩, ⟨.polynomial 59, [105, 10, 54, 6, 24, 16, 47], ⟨58, true, (254853/500000)⟩⟩, ⟨.polynomial 17, [88, 101, 95, 17, 2, 92, 76], ⟨357, true, (251949/1000000)⟩⟩, ⟨.polynomial 45, [87, 18, 89, 46, 43, 93, 77], ⟨567, true, (179179/1000000)⟩⟩, ⟨.polynomial 19, [108, 94, 25, 24, 51, 29, 49], ⟨47, true, (150383/500000)⟩⟩, ⟨.polynomial 60, [25, 92, 98, 20, 23, 93, 50], ⟨479, true, (134453/1000000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (134453/1000000)⟩, ⟨47, true, (150383/500000)⟩, ⟨567, true, (179179/1000000)⟩, ⟨357, true, (251949/1000000)⟩, ⟨58, true, (254853/500000)⟩, ⟨46, true, (46949/250000)⟩, ⟨359, true, (2283/10000)⟩, ⟨568, true, (92497/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨479, true, (134453/1000000)⟩, ⟨47, true, (150383/500000)⟩, ⟨567, true, (179179/1000000)⟩, ⟨357, true, (251949/1000000)⟩, ⟨58, true, (254853/500000)⟩, ⟨46, true, (46949/250000)⟩, ⟨359, true, (2283/10000)⟩, ⟨568, true, (92497/500000)⟩, ⟨178, true, (147017/1000000)⟩, ⟨137, true, (130189/500000)⟩, ⟨17, true, (81879/500000)⟩, ⟨14, true, (395101/1000000)⟩, ⟨589, true, (23347/200000)⟩, ⟨489, true, (124283/1000000)⟩, ⟨458, false, (45003/200000)⟩, ⟨148, true, (214873/1000000)⟩, ⟨345, true, (104489/500000)⟩, ⟨136, true, (42511/250000)⟩, ⟨36, true, (17769/100000)⟩, ⟨156, true, (219091/500000)⟩, ⟨145, true, (337629/1000000)⟩, ⟨135, true, (151049/250000)⟩, ⟨349, true, (873/2000)⟩, ⟨467, false, (68093/250000)⟩, ⟨347, true, (97953/250000)⟩, ⟨15, true, (348297/1000000)⟩, ⟨39, true, (611649/1000000)⟩, ⟨457, true, (151629/1000000)⟩, ⟨37, true, (425649/1000000)⟩, ⟨478, false, (282641/1000000)⟩, ⟨347, false, (114593/250000)⟩, ⟨478, true, (130359/1000000)⟩, ⟨468, false, (98827/500000)⟩, ⟨146, false, (188191/500000)⟩, ⟨67, false, (111087/250000)⟩, ⟨134, false, (132667/200000)⟩, ⟨13, true, (43459/125000)⟩, ⟨168, true, (184713/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨145, false, (211091/500000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 38, 39, 40, 42, 52, 53, 58, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [16, 37, 60, 17, 65, 19, 33], ⟨358, true, (63211/250000)⟩⟩, ⟨.polynomial 62, [22, 70, 26, 64, 37, 8, 52], ⟨168, true, (188967/1000000)⟩⟩, ⟨.polynomial 47, [18, 0, 22, 65, 23, 59, 37], ⟨568, true, (23947/125000)⟩⟩, ⟨.polynomial 67, [1, 3, 60, 56, 18, 55, 36], ⟨789, true, (5743/40000)⟩⟩, ⟨.polynomial 48, [22, 9, 70], ⟨34, true, (229243/500000)⟩⟩, ⟨.polynomial 24, [6, 73, 5], ⟨49, true, (528219/1000000)⟩⟩, ⟨.polynomial 25, [77, 16, 62], ⟨15, true, (174879/500000)⟩⟩, ⟨.polynomial 26, [10, 16, 63], ⟨135, true, (605327/1000000)⟩⟩]
def state33 : List Endpoint := [⟨135, true, (605327/1000000)⟩, ⟨15, true, (174879/500000)⟩, ⟨49, true, (528219/1000000)⟩, ⟨34, true, (229243/500000)⟩, ⟨789, true, (5743/40000)⟩, ⟨568, true, (23947/125000)⟩, ⟨168, true, (188967/1000000)⟩, ⟨358, true, (63211/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 63, [41, 40, 6], ⟨148, false, (385069/1000000)⟩⟩, ⟨.polynomial 64, [32, 43], ⟨47, false, (481527/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨13, true, (174879/500000)⟩⟩, ⟨.polynomial 31, [31], ⟨134, false, (662371/1000000)⟩⟩, ⟨.polynomial 32, [28], ⟨135, false, (395511/500000)⟩⟩, ⟨.polynomial 32, [5], ⟨345, false, (394673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 77, 83, 32, 25, 81, 29], ⟨146, true, (78629/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 78, 84, 33, 16, 39, 46], ⟨467, true, (104791/500000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (104791/500000)⟩, ⟨146, true, (78629/250000)⟩, ⟨345, false, (394673/1000000)⟩, ⟨135, false, (395511/500000)⟩, ⟨134, false, (662371/1000000)⟩, ⟨13, true, (174879/500000)⟩, ⟨47, false, (481527/1000000)⟩, ⟨148, false, (385069/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [66, 79, 85, 34, 10, 38, 29], ⟨469, true, (127829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [67, 80, 86, 35, 87, 23, 29], ⟨569, true, (20871/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 81, 87, 36, 28, 27, 26], ⟨167, true, (170883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [49, 3, 83, 85, 14, 47], ⟨36, true, (179383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [50, 4, 84, 86, 60, 10], ⟨67, false, (44241/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [51, 5, 85, 87, 7, 60], ⟨456, false, (282441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [52, 6, 86, 88, 10, 80], ⟨146, false, (374723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [53, 7, 87, 89, 70, 52], ⟨468, false, (47599/250000)⟩⟩]
def state35 : List Endpoint := [⟨468, false, (47599/250000)⟩, ⟨146, false, (374723/1000000)⟩, ⟨456, false, (282441/1000000)⟩, ⟨67, false, (44241/100000)⟩, ⟨36, true, (179383/1000000)⟩, ⟨167, true, (170883/1000000)⟩, ⟨569, true, (20871/125000)⟩, ⟨469, true, (127829/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [11, 80, 33, 27, 70, 69], ⟨378, false, (500647/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [12, 81, 34, 28, 90, 85, 40], ⟨478, true, (131817/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [70, 82, 84, 53, 37, 19], ⟨17, true, (2051/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 83, 85, 54, 13, 15], ⟨347, false, (114373/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [72, 84, 86, 55, 95, 20], ⟨137, true, (65157/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [73, 85, 87, 56, 43, 20], ⟨478, false, (66247/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [73, 83, 30, 88, 25, 19, 56], ⟨37, true, (431399/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [72, 27, 84, 39, 51, 91, 90], ⟨457, true, (153693/1000000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (153693/1000000)⟩, ⟨37, true, (431399/1000000)⟩, ⟨478, false, (66247/250000)⟩, ⟨137, true, (65157/250000)⟩, ⟨347, false, (114373/250000)⟩, ⟨17, true, (2051/12500)⟩, ⟨478, true, (131817/1000000)⟩, ⟨378, false, (500647/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨457, true, (153693/1000000)⟩, ⟨37, true, (431399/1000000)⟩, ⟨478, false, (66247/250000)⟩, ⟨137, true, (65157/250000)⟩, ⟨347, false, (114373/250000)⟩, ⟨17, true, (2051/12500)⟩, ⟨478, true, (131817/1000000)⟩, ⟨378, false, (500647/1000000)⟩, ⟨468, false, (47599/250000)⟩, ⟨146, false, (374723/1000000)⟩, ⟨456, false, (282441/1000000)⟩, ⟨67, false, (44241/100000)⟩, ⟨36, true, (179383/1000000)⟩, ⟨167, true, (170883/1000000)⟩, ⟨569, true, (20871/125000)⟩, ⟨469, true, (127829/500000)⟩, ⟨467, true, (104791/500000)⟩, ⟨146, true, (78629/250000)⟩, ⟨345, false, (394673/1000000)⟩, ⟨135, false, (395511/500000)⟩, ⟨134, false, (662371/1000000)⟩, ⟨13, true, (174879/500000)⟩, ⟨148, false, (385069/1000000)⟩, ⟨568, true, (23947/125000)⟩, ⟨168, true, (188967/1000000)⟩, ⟨358, true, (63211/250000)⟩, ⟨567, true, (179179/1000000)⟩, ⟨357, true, (251949/1000000)⟩, ⟨58, true, (254853/500000)⟩, ⟨46, true, (46949/250000)⟩, ⟨14, true, (395101/1000000)⟩, ⟨148, true, (214873/1000000)⟩, ⟨479, false, (13481/62500)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨145, false, (211091/500000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (288909/500000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 29, 30, 31, 34, 35, 36, 37, 43, 47, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [12, 29, 60], ⟨34, true, (460179/1000000)⟩⟩, ⟨.polynomial 51, [13, 64, 58], ⟨38, true, (365383/1000000)⟩⟩, ⟨.polynomial 0, [3, 64, 57], ⟨39, true, (617399/1000000)⟩⟩, ⟨.polynomial 33, [68, 8, 53], ⟨15, true, (1094/3125)⟩⟩, ⟨.polynomial 34, [64, 62, 20], ⟨347, true, (197791/500000)⟩⟩, ⟨.polynomial 34, [9, 65, 63], ⟨467, false, (67873/250000)⟩⟩, ⟨.polynomial 35, [66, 62, 21], ⟨349, true, (220829/500000)⟩⟩, ⟨.polynomial 36, [34, 10, 57], ⟨135, true, (605577/1000000)⟩⟩]
def state37 : List Endpoint := [⟨135, true, (605577/1000000)⟩, ⟨349, true, (220829/500000)⟩, ⟨467, false, (67873/250000)⟩, ⟨347, true, (197791/500000)⟩, ⟨15, true, (1094/3125)⟩, ⟨39, true, (617399/1000000)⟩, ⟨38, true, (365383/1000000)⟩, ⟨34, true, (460179/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 1, [8, 60, 58], ⟨145, true, (339693/1000000)⟩⟩, ⟨.polynomial 52, [59, 35, 22], ⟨156, true, (221531/500000)⟩⟩, ⟨.polynomial 39, [9, 68, 11, 70, 14], ⟨36, true, (181241/1000000)⟩⟩, ⟨.polynomial 40, [72, 69, 71, 14, 15], ⟨136, true, (170441/1000000)⟩⟩, ⟨.polynomial 66, [42, 63, 41, 43, 21], ⟨48, true, (205743/1000000)⟩⟩, ⟨.polynomial 5, [74, 67, 72, 4, 35], ⟨345, true, (27699/125000)⟩⟩, ⟨.polynomial 5, [75, 68, 73, 5, 32], ⟨148, true, (1081/5000)⟩⟩, ⟨.polynomial 55, [74, 68, 8, 69, 33], ⟨489, true, (25197/200000)⟩⟩]
def state38 : List Endpoint := [⟨489, true, (25197/200000)⟩, ⟨148, true, (1081/5000)⟩, ⟨345, true, (27699/125000)⟩, ⟨48, true, (205743/1000000)⟩, ⟨136, true, (170441/1000000)⟩, ⟨36, true, (181241/1000000)⟩, ⟨156, true, (221531/500000)⟩, ⟨145, true, (339693/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 8, [44, 69, 80, 70, 59], ⟨589, true, (11989/100000)⟩⟩, ⟨.polynomial 41, [38, 8, 13, 78, 36], ⟨14, true, (405921/1000000)⟩⟩, ⟨.polynomial 10, [0, 68, 14, 70, 56], ⟨17, true, (33307/200000)⟩⟩, ⟨.polynomial 12, [80, 69, 11, 71, 57], ⟨137, true, (260683/1000000)⟩⟩, ⟨.polynomial 42, [13, 68, 75, 73, 52], ⟨359, true, (57631/250000)⟩⟩, ⟨.polynomial 58, [72, 22, 84, 16, 8, 79, 28], ⟨46, true, (95919/500000)⟩⟩, ⟨.polynomial 59, [88, 7, 47, 4, 20, 13, 42], ⟨58, true, (264831/500000)⟩⟩, ⟨.polynomial 17, [71, 84, 78, 14, 2, 75, 60], ⟨357, true, (252893/1000000)⟩⟩]
def state39 : List Endpoint := [⟨357, true, (252893/1000000)⟩, ⟨58, true, (264831/500000)⟩, ⟨46, true, (95919/500000)⟩, ⟨359, true, (57631/250000)⟩, ⟨137, true, (260683/1000000)⟩, ⟨17, true, (33307/200000)⟩, ⟨14, true, (405921/1000000)⟩, ⟨589, true, (11989/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [70, 15, 72, 41, 38, 76, 61], ⟨567, true, (45223/250000)⟩⟩, ⟨.polynomial 19, [91, 77, 21, 20, 46, 25, 44], ⟨47, true, (310503/1000000)⟩⟩, ⟨.polynomial 60, [21, 75, 81, 17, 19, 76, 45], ⟨479, true, (138371/1000000)⟩⟩, ⟨.polynomial 61, [13, 51, 81, 15, 86, 17, 36], ⟨358, true, (132003/500000)⟩⟩, ⟨.polynomial 68, [51, 80, 79, 78, 82, 41, 38], ⟨178, true, (14997/100000)⟩⟩, ⟨.polynomial 62, [21, 92, 25, 86, 50, 52, 74], ⟨168, true, (48163/250000)⟩⟩, ⟨.polynomial 67, [0, 3, 81, 77, 15, 76, 39], ⟨789, true, (147877/1000000)⟩⟩, ⟨.polynomial 48, [20, 9, 91], ⟨34, true, (466079/1000000)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (466079/1000000)⟩, ⟨789, true, (147877/1000000)⟩, ⟨168, true, (48163/250000)⟩, ⟨178, true, (14997/100000)⟩, ⟨358, true, (132003/500000)⟩, ⟨479, true, (138371/1000000)⟩, ⟨47, true, (310503/1000000)⟩, ⟨567, true, (45223/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨34, true, (466079/1000000)⟩, ⟨789, true, (147877/1000000)⟩, ⟨168, true, (48163/250000)⟩, ⟨178, true, (14997/100000)⟩, ⟨358, true, (132003/500000)⟩, ⟨479, true, (138371/1000000)⟩, ⟨47, true, (310503/1000000)⟩, ⟨567, true, (45223/250000)⟩, ⟨357, true, (252893/1000000)⟩, ⟨58, true, (264831/500000)⟩, ⟨46, true, (95919/500000)⟩, ⟨359, true, (57631/250000)⟩, ⟨137, true, (260683/1000000)⟩, ⟨17, true, (33307/200000)⟩, ⟨14, true, (405921/1000000)⟩, ⟨589, true, (11989/100000)⟩, ⟨489, true, (25197/200000)⟩, ⟨148, true, (1081/5000)⟩, ⟨345, true, (27699/125000)⟩, ⟨136, true, (170441/1000000)⟩, ⟨36, true, (181241/1000000)⟩, ⟨145, true, (339693/1000000)⟩, ⟨349, true, (220829/500000)⟩, ⟨467, false, (67873/250000)⟩, ⟨347, true, (197791/500000)⟩, ⟨39, true, (617399/1000000)⟩, ⟨457, true, (153693/1000000)⟩, ⟨37, true, (431399/1000000)⟩, ⟨478, false, (66247/250000)⟩, ⟨347, false, (114373/250000)⟩, ⟨478, true, (131817/1000000)⟩, ⟨468, false, (47599/250000)⟩, ⟨146, false, (374723/1000000)⟩, ⟨67, false, (44241/100000)⟩, ⟨146, true, (78629/250000)⟩, ⟨457, false, (118091/500000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨138, false, (325478434617/500000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 29, 32, 33, 34, 36, 38, 40, 41, 43, 49, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 24, [6, 62, 5], ⟨49, true, (270937/500000)⟩⟩, ⟨.polynomial 25, [66, 14, 52], ⟨15, true, (70507/200000)⟩⟩, ⟨.polynomial 69, [63, 21, 36], ⟨134, true, (577957/1000000)⟩⟩, ⟨.polynomial 26, [11, 15, 54], ⟨135, true, (37911/62500)⟩⟩, ⟨.polynomial 63, [36, 35, 6], ⟨148, false, (372467/1000000)⟩⟩, ⟨.polynomial 64, [28, 38], ⟨47, false, (47837/100000)⟩⟩, ⟨.polynomial 30, [4], ⟨13, true, (70507/200000)⟩⟩, ⟨.polynomial 31, [28], ⟨134, false, (660307/1000000)⟩⟩]
def state41 : List Endpoint := [⟨134, false, (660307/1000000)⟩, ⟨13, true, (70507/200000)⟩, ⟨47, false, (47837/100000)⟩, ⟨148, false, (372467/1000000)⟩, ⟨135, true, (37911/62500)⟩, ⟨134, true, (577957/1000000)⟩, ⟨15, true, (70507/200000)⟩, ⟨49, true, (270937/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 31, [5], ⟨145, false, (422043/1000000)⟩⟩, ⟨.polynomial 32, [27], ⟨135, false, (97301/125000)⟩⟩, ⟨.polynomial 32, [6], ⟨345, false, (24589/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [56, 69, 74, 31, 25, 8, 28], ⟨146, true, (158683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [57, 70, 75, 32, 18, 36, 42], ⟨467, true, (212983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 71, 76, 33, 12, 35, 29], ⟨469, true, (260187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [59, 72, 77, 34, 78, 25, 29], ⟨569, true, (169373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 73, 78, 35, 28, 27, 18], ⟨167, true, (86659/500000)⟩⟩]
def state42 : List Endpoint := [⟨167, true, (86659/500000)⟩, ⟨569, true, (169373/1000000)⟩, ⟨469, true, (260187/1000000)⟩, ⟨467, true, (212983/1000000)⟩, ⟨146, true, (158683/500000)⟩, ⟨345, false, (24589/62500)⟩, ⟨135, false, (97301/125000)⟩, ⟨145, false, (422043/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [45, 3, 75, 77, 16, 43], ⟨36, true, (182441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [46, 4, 76, 78, 53, 11], ⟨67, false, (13797/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [47, 5, 77, 79, 15, 30], ⟨136, true, (2131/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [48, 6, 78, 80, 8, 54], ⟨456, false, (70371/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [49, 7, 79, 81, 12, 73], ⟨146, false, (74589/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [50, 8, 80, 82, 63, 49], ⟨468, false, (36761/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [12, 73, 34, 30, 63, 62], ⟨378, false, (498123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 74, 35, 31, 83, 78, 40], ⟨478, true, (5321/40000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (5321/40000)⟩, ⟨378, false, (498123/1000000)⟩, ⟨468, false, (36761/200000)⟩, ⟨146, false, (74589/200000)⟩, ⟨456, false, (70371/250000)⟩, ⟨136, true, (2131/12500)⟩, ⟨67, false, (13797/31250)⟩, ⟨36, true, (182441/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [64, 26, 82, 5, 42, 45, 79], ⟨456, true, (166301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [16, 76, 78, 51, 39, 23], ⟨17, true, (16713/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 77, 79, 52, 15, 18], ⟨347, false, (91199/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 78, 80, 53, 24, 23], ⟨137, true, (261019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [19, 79, 81, 54, 19], ⟨457, false, (236043/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [20, 80, 82, 55, 83, 68], ⟨479, false, (53907/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [21, 81, 83, 56, 85, 68], ⟨578, false, (22431/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [70, 79, 36, 84, 31, 24, 56], ⟨37, true, (108973/250000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (108973/250000)⟩, ⟨578, false, (22431/62500)⟩, ⟨479, false, (53907/250000)⟩, ⟨457, false, (236043/1000000)⟩, ⟨137, true, (261019/1000000)⟩, ⟨347, false, (91199/200000)⟩, ⟨17, true, (16713/100000)⟩, ⟨456, true, (166301/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [69, 33, 80, 35, 53, 87, 86], ⟨457, true, (156039/1000000)⟩⟩, ⟨.polynomial 50, [16, 43, 94], ⟨34, true, (467279/1000000)⟩⟩, ⟨.polynomial 51, [17, 97, 92], ⟨38, true, (368441/1000000)⟩⟩, ⟨.polynomial 0, [3, 97, 91], ⟨39, true, (155473/250000)⟩⟩, ⟨.polynomial 33, [101, 10, 87], ⟨15, true, (35313/100000)⟩⟩, ⟨.polynomial 70, [98, 18, 25], ⟨134, true, (290423/500000)⟩⟩, ⟨.polynomial 34, [99, 97, 25], ⟨347, true, (398983/1000000)⟩⟩, ⟨.polynomial 34, [12, 100, 98], ⟨467, false, (53999/200000)⟩⟩]
def state45 : List Endpoint := [⟨467, false, (53999/200000)⟩, ⟨347, true, (398983/1000000)⟩, ⟨134, true, (290423/500000)⟩, ⟨15, true, (35313/100000)⟩, ⟨39, true, (155473/250000)⟩, ⟨38, true, (368441/1000000)⟩, ⟨34, true, (467279/1000000)⟩, ⟨457, true, (156039/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨467, false, (53999/200000)⟩, ⟨347, true, (398983/1000000)⟩, ⟨134, true, (290423/500000)⟩, ⟨15, true, (35313/100000)⟩, ⟨39, true, (155473/250000)⟩, ⟨38, true, (368441/1000000)⟩, ⟨34, true, (467279/1000000)⟩, ⟨457, true, (156039/1000000)⟩, ⟨37, true, (108973/250000)⟩, ⟨578, false, (22431/62500)⟩, ⟨479, false, (53907/250000)⟩, ⟨457, false, (236043/1000000)⟩, ⟨137, true, (261019/1000000)⟩, ⟨347, false, (91199/200000)⟩, ⟨456, true, (166301/1000000)⟩, ⟨478, true, (5321/40000)⟩, ⟨378, false, (498123/1000000)⟩, ⟨468, false, (36761/200000)⟩, ⟨146, false, (74589/200000)⟩, ⟨456, false, (70371/250000)⟩, ⟨67, false, (13797/31250)⟩, ⟨167, true, (86659/500000)⟩, ⟨569, true, (169373/1000000)⟩, ⟨469, true, (260187/1000000)⟩, ⟨146, true, (158683/500000)⟩, ⟨345, false, (24589/62500)⟩, ⟨135, false, (97301/125000)⟩, ⟨145, false, (422043/1000000)⟩, ⟨134, false, (660307/1000000)⟩, ⟨13, true, (70507/200000)⟩, ⟨148, false, (372467/1000000)⟩, ⟨168, true, (48163/250000)⟩, ⟨358, true, (132003/500000)⟩, ⟨567, true, (45223/250000)⟩, ⟨357, true, (252893/1000000)⟩, ⟨58, true, (264831/500000)⟩, ⟨46, true, (95919/500000)⟩, ⟨14, true, (405921/1000000)⟩, ⟨148, true, (1081/5000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (28695756091/50000000000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 42, 44, 47, 48, 49, 50, 54, 57, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [63, 59, 23], ⟨349, true, (446187/1000000)⟩⟩, ⟨.polynomial 36, [35, 13, 54], ⟨135, true, (9483/15625)⟩⟩, ⟨.polynomial 1, [9, 57, 55], ⟨145, true, (342039/1000000)⟩⟩, ⟨.polynomial 52, [56, 36, 24], ⟨156, true, (44721/100000)⟩⟩, ⟨.polynomial 39, [10, 65, 12, 67, 17], ⟨36, true, (184201/1000000)⟩⟩, ⟨.polynomial 40, [7, 66, 68, 17, 18], ⟨136, true, (85849/500000)⟩⟩, ⟨.polynomial 66, [43, 60, 42, 44, 24], ⟨48, true, (212433/1000000)⟩⟩, ⟨.polynomial 5, [9, 64, 69, 4, 37], ⟨345, true, (230431/1000000)⟩⟩]
def state46 : List Endpoint := [⟨345, true, (230431/1000000)⟩, ⟨48, true, (212433/1000000)⟩, ⟨136, true, (85849/500000)⟩, ⟨36, true, (184201/1000000)⟩, ⟨156, true, (44721/100000)⟩, ⟨145, true, (342039/1000000)⟩, ⟨135, true, (9483/15625)⟩, ⟨349, true, (446187/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 5, [10, 65, 70, 5, 33], ⟨148, true, (218157/1000000)⟩⟩, ⟨.polynomial 8, [44, 65, 75, 66, 55], ⟨589, true, (122923/1000000)⟩⟩, ⟨.polynomial 41, [39, 7, 13, 12, 36], ⟨14, true, (418411/1000000)⟩⟩, ⟨.polynomial 10, [0, 64, 14, 66, 38], ⟨17, true, (85007/500000)⟩⟩, ⟨.polynomial 12, [14, 65, 10, 67, 39], ⟨137, true, (26173/100000)⟩⟩, ⟨.polynomial 65, [27, 44, 67, 9, 31], ⟨568, true, (7897/40000)⟩⟩, ⟨.polynomial 42, [13, 65, 72, 70, 24], ⟨359, true, (4651/20000)⟩⟩, ⟨.polynomial 58, [69, 23, 80, 16, 8, 76, 31], ⟨46, true, (195533/1000000)⟩⟩]
def state47 : List Endpoint := [⟨46, true, (195533/1000000)⟩, ⟨359, true, (4651/20000)⟩, ⟨568, true, (7897/40000)⟩, ⟨137, true, (26173/100000)⟩, ⟨17, true, (85007/500000)⟩, ⟨14, true, (418411/1000000)⟩, ⟨589, true, (122923/1000000)⟩, ⟨148, true, (218157/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [84, 7, 48, 5, 21, 13, 44], ⟨58, true, (547757/1000000)⟩⟩, ⟨.polynomial 17, [68, 19, 75, 14, 2, 72, 59], ⟨357, true, (63631/250000)⟩⟩, ⟨.polynomial 45, [67, 15, 69, 42, 40, 73, 60], ⟨567, true, (91283/500000)⟩⟩, ⟨.polynomial 19, [87, 74, 22, 20, 48, 26, 45], ⟨47, true, (160119/500000)⟩⟩, ⟨.polynomial 60, [21, 72, 78, 17, 19, 73, 46], ⟨479, true, (141841/1000000)⟩⟩, ⟨.polynomial 68, [7, 76, 75, 74, 78, 42, 40], ⟨178, true, (2394/15625)⟩⟩, ⟨.polynomial 62, [20, 87, 25, 82, 51, 8, 70], ⟨168, true, (98181/500000)⟩⟩, ⟨.polynomial 67, [0, 2, 77, 73, 14, 72, 41], ⟨789, true, (152273/1000000)⟩⟩]
def state48 : List Endpoint := [⟨789, true, (152273/1000000)⟩, ⟨168, true, (98181/500000)⟩, ⟨178, true, (2394/15625)⟩, ⟨479, true, (141841/1000000)⟩, ⟨47, true, (160119/500000)⟩, ⟨567, true, (91283/500000)⟩, ⟨357, true, (63631/250000)⟩, ⟨58, true, (547757/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [19, 8, 87], ⟨34, true, (236367/500000)⟩⟩, ⟨.polynomial 25, [92, 13, 78], ⟨15, true, (178007/500000)⟩⟩, ⟨.polynomial 69, [89, 20, 50], ⟨134, true, (36379/62500)⟩⟩, ⟨.polynomial 71, [55, 71, 18], ⟨138, false, (324231/500000)⟩⟩, ⟨.polynomial 26, [10, 15, 81], ⟨135, true, (304627/500000)⟩⟩, ⟨.polynomial 63, [47, 46, 6], ⟨148, false, (90097/250000)⟩⟩, ⟨.polynomial 28, [85, 9, 80], ⟨149, true, (327841/1000000)⟩⟩, ⟨.polynomial 64, [31, 51], ⟨47, false, (474991/1000000)⟩⟩]
def state49 : List Endpoint := [⟨47, false, (474991/1000000)⟩, ⟨149, true, (327841/1000000)⟩, ⟨148, false, (90097/250000)⟩, ⟨135, true, (304627/500000)⟩, ⟨138, false, (324231/500000)⟩, ⟨134, true, (36379/62500)⟩, ⟨15, true, (178007/500000)⟩, ⟨34, true, (236367/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨47, false, (474991/1000000)⟩, ⟨149, true, (327841/1000000)⟩, ⟨148, false, (90097/250000)⟩, ⟨135, true, (304627/500000)⟩, ⟨138, false, (324231/500000)⟩, ⟨134, true, (36379/62500)⟩, ⟨15, true, (178007/500000)⟩, ⟨34, true, (236367/500000)⟩, ⟨789, true, (152273/1000000)⟩, ⟨168, true, (98181/500000)⟩, ⟨178, true, (2394/15625)⟩, ⟨479, true, (141841/1000000)⟩, ⟨47, true, (160119/500000)⟩, ⟨567, true, (91283/500000)⟩, ⟨357, true, (63631/250000)⟩, ⟨58, true, (547757/1000000)⟩, ⟨46, true, (195533/1000000)⟩, ⟨359, true, (4651/20000)⟩, ⟨137, true, (26173/100000)⟩, ⟨17, true, (85007/500000)⟩, ⟨14, true, (418411/1000000)⟩, ⟨589, true, (122923/1000000)⟩, ⟨148, true, (218157/1000000)⟩, ⟨345, true, (230431/1000000)⟩, ⟨136, true, (85849/500000)⟩, ⟨36, true, (184201/1000000)⟩, ⟨145, true, (342039/1000000)⟩, ⟨349, true, (446187/1000000)⟩, ⟨347, true, (398983/1000000)⟩, ⟨39, true, (155473/250000)⟩, ⟨457, true, (156039/1000000)⟩, ⟨37, true, (108973/250000)⟩, ⟨578, false, (22431/62500)⟩, ⟨457, false, (236043/1000000)⟩, ⟨347, false, (91199/200000)⟩, ⟨478, true, (5321/40000)⟩, ⟨37, false, (36257/62500)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨158, false, (678343974159/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 33, 36, 39, 40, 41, 43, 45, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [6], ⟨13, true, (178007/500000)⟩⟩, ⟨.polynomial 31, [27], ⟨134, false, (657961/1000000)⟩⟩, ⟨.polynomial 31, [7], ⟨145, false, (26121/62500)⟩⟩, ⟨.polynomial 32, [26], ⟨135, false, (769569/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨345, false, (195373/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 61, 66, 30, 25, 10, 27], ⟨146, true, (6433/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 62, 67, 31, 18, 34, 41], ⟨467, true, (216157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [51, 63, 68, 32, 69, 24, 28], ⟨569, true, (34333/200000)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (34333/200000)⟩, ⟨467, true, (216157/1000000)⟩, ⟨146, true, (6433/20000)⟩, ⟨345, false, (195373/500000)⟩, ⟨135, false, (769569/1000000)⟩, ⟨145, false, (26121/62500)⟩, ⟨134, false, (657961/1000000)⟩, ⟨13, true, (178007/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 64, 69, 33, 27, 26, 18], ⟨167, true, (44051/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 3, 33, 68, 36, 10], ⟨469, true, (264461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [44, 3, 67, 69, 17, 41], ⟨36, true, (185313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [45, 4, 68, 70, 47, 11], ⟨67, false, (11009/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [46, 5, 69, 71, 17, 30], ⟨136, true, (172091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [47, 6, 70, 72, 8, 46], ⟨456, false, (139751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [48, 7, 71, 73, 12, 65], ⟨146, false, (92653/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [49, 8, 72, 74, 55, 68, 47], ⟨568, false, (306951/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, false, (306951/1000000)⟩, ⟨146, false, (92653/250000)⟩, ⟨456, false, (139751/500000)⟩, ⟨136, true, (172091/1000000)⟩, ⟨67, false, (11009/25000)⟩, ⟨36, true, (185313/1000000)⟩, ⟨469, true, (264461/1000000)⟩, ⟨167, true, (44051/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [12, 65, 34, 30, 56, 20], ⟨378, false, (247359/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 66, 35, 31, 75, 70, 39], ⟨478, true, (134393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [15, 67, 69, 48, 38, 24], ⟨17, true, (86163/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 68, 70, 49, 14, 17], ⟨347, false, (452089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 69, 71, 50, 25, 23], ⟨137, true, (132547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [18, 70, 72, 51, 18], ⟨457, false, (3624/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [19, 71, 73, 52, 74, 61], ⟨479, false, (106799/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [20, 72, 74, 53, 76, 61], ⟨578, false, (355757/1000000)⟩⟩]
def state52 : List Endpoint := [⟨578, false, (355757/1000000)⟩, ⟨479, false, (106799/500000)⟩, ⟨457, false, (3624/15625)⟩, ⟨137, true, (132547/500000)⟩, ⟨347, false, (452089/1000000)⟩, ⟨17, true, (86163/500000)⟩, ⟨478, true, (134393/1000000)⟩, ⟨378, false, (247359/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,9, true⟩, [21, 73, 75, 54, 25, 72], ⟨179, true, (46823/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [64, 0, 36, 76, 32, 24, 54], ⟨37, true, (55059/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [63, 34, 1, 36, 52, 79, 78], ⟨457, true, (15853/100000)⟩⟩, ⟨.polynomial 50, [16, 43, 86], ⟨34, true, (236923/500000)⟩⟩, ⟨.polynomial 0, [2, 88, 82], ⟨39, true, (78309/125000)⟩⟩, ⟨.polynomial 33, [92, 10, 78], ⟨15, true, (179163/500000)⟩⟩, ⟨.polynomial 70, [89, 17, 24], ⟨134, true, (586741/1000000)⟩⟩, ⟨.polynomial 34, [90, 88, 24], ⟨347, true, (402157/1000000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (402157/1000000)⟩, ⟨134, true, (586741/1000000)⟩, ⟨15, true, (179163/500000)⟩, ⟨39, true, (78309/125000)⟩, ⟨34, true, (236923/500000)⟩, ⟨457, true, (15853/100000)⟩, ⟨37, true, (55059/125000)⟩, ⟨179, true, (46823/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨347, true, (402157/1000000)⟩, ⟨134, true, (586741/1000000)⟩, ⟨15, true, (179163/500000)⟩, ⟨39, true, (78309/125000)⟩, ⟨34, true, (236923/500000)⟩, ⟨457, true, (15853/100000)⟩, ⟨37, true, (55059/125000)⟩, ⟨179, true, (46823/500000)⟩, ⟨578, false, (355757/1000000)⟩, ⟨479, false, (106799/500000)⟩, ⟨457, false, (3624/15625)⟩, ⟨137, true, (132547/500000)⟩, ⟨347, false, (452089/1000000)⟩, ⟨478, true, (134393/1000000)⟩, ⟨378, false, (247359/500000)⟩, ⟨568, false, (306951/1000000)⟩, ⟨146, false, (92653/250000)⟩, ⟨456, false, (139751/500000)⟩, ⟨67, false, (11009/25000)⟩, ⟨469, true, (264461/1000000)⟩, ⟨167, true, (44051/250000)⟩, ⟨569, true, (34333/200000)⟩, ⟨146, true, (6433/20000)⟩, ⟨135, false, (769569/1000000)⟩, ⟨145, false, (26121/62500)⟩, ⟨134, false, (657961/1000000)⟩, ⟨13, true, (178007/500000)⟩, ⟨148, false, (90097/250000)⟩, ⟨168, true, (98181/500000)⟩, ⟨479, true, (141841/1000000)⟩, ⟨567, true, (91283/500000)⟩, ⟨357, true, (63631/250000)⟩, ⟨58, true, (547757/1000000)⟩, ⟨46, true, (195533/1000000)⟩, ⟨14, true, (418411/1000000)⟩, ⟨148, true, (218157/1000000)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨45, false, (122361538381/200000000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 28, 29, 30, 31, 34, 41, 43, 45, 46, 47, 48, 52, 54, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [12, 56, 54], ⟨467, false, (266089/1000000)⟩⟩, ⟨.polynomial 35, [57, 54, 20], ⟨349, true, (450461/1000000)⟩⟩, ⟨.polynomial 36, [33, 13, 49], ⟨135, true, (306309/500000)⟩⟩, ⟨.polynomial 1, [8, 52, 50], ⟨145, true, (34453/100000)⟩⟩, ⟨.polynomial 72, [53, 33, 11], ⟨149, true, (328487/1000000)⟩⟩, ⟨.polynomial 52, [52, 35, 25], ⟨156, true, (45177/100000)⟩⟩, ⟨.polynomial 39, [10, 60, 12, 62, 18], ⟨36, true, (37617/200000)⟩⟩, ⟨.polynomial 40, [8, 61, 63, 18, 19], ⟨136, true, (2738/15625)⟩⟩]
def state54 : List Endpoint := [⟨136, true, (2738/15625)⟩, ⟨36, true, (37617/200000)⟩, ⟨156, true, (45177/100000)⟩, ⟨149, true, (328487/1000000)⟩, ⟨145, true, (34453/100000)⟩, ⟨135, true, (306309/500000)⟩, ⟨349, true, (450461/1000000)⟩, ⟨467, false, (266089/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [42, 56, 41, 43, 24], ⟨48, true, (220093/1000000)⟩⟩, ⟨.polynomial 5, [10, 60, 64, 5, 36], ⟨345, true, (240319/1000000)⟩⟩, ⟨.polynomial 73, [66, 5, 8, 32, 35], ⟨469, true, (133321/500000)⟩⟩, ⟨.polynomial 74, [7, 59, 62, 33, 38], ⟨456, true, (171911/1000000)⟩⟩, ⟨.polynomial 74, [8, 60, 63, 34, 29], ⟨148, true, (221661/1000000)⟩⟩, ⟨.polynomial 8, [45, 63, 71, 64, 54], ⟨589, true, (62837/500000)⟩⟩, ⟨.polynomial 41, [40, 10, 16, 15, 37], ⟨14, true, (216291/500000)⟩⟩, ⟨.polynomial 10, [0, 62, 17, 64, 39], ⟨17, true, (87997/500000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (87997/500000)⟩, ⟨14, true, (216291/500000)⟩, ⟨589, true, (62837/500000)⟩, ⟨148, true, (221661/1000000)⟩, ⟨456, true, (171911/1000000)⟩, ⟨469, true, (133321/500000)⟩, ⟨345, true, (240319/1000000)⟩, ⟨48, true, (220093/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 12, [17, 63, 13, 65, 40], ⟨137, true, (266883/1000000)⟩⟩, ⟨.polynomial 75, [73, 45, 9, 65, 33], ⟨368, true, (46623/500000)⟩⟩, ⟨.polynomial 65, [6, 46, 66, 12, 34], ⟨568, true, (204449/1000000)⟩⟩, ⟨.polynomial 65, [35, 34, 7, 47, 13], ⟨468, false, (2767/15625)⟩⟩, ⟨.polynomial 76, [69, 65, 49, 67, 30], ⟨179, true, (23541/250000)⟩⟩, ⟨.polynomial 42, [19, 66, 73, 71, 30], ⟨359, true, (236621/1000000)⟩⟩, ⟨.polynomial 58, [70, 28, 79, 22, 13, 76, 36], ⟨46, true, (6243/31250)⟩⟩, ⟨.polynomial 17, [68, 24, 75, 19, 1, 72, 60], ⟨357, true, (64317/250000)⟩⟩]
def state56 : List Endpoint := [⟨357, true, (64317/250000)⟩, ⟨46, true, (6243/31250)⟩, ⟨359, true, (236621/1000000)⟩, ⟨179, true, (23541/250000)⟩, ⟨468, false, (2767/15625)⟩, ⟨568, true, (204449/1000000)⟩, ⟨368, true, (46623/500000)⟩, ⟨137, true, (266883/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [68, 20, 69, 46, 45, 73, 61], ⟨567, true, (184563/1000000)⟩⟩, ⟨.polynomial 77, [22, 2, 27, 81, 51, 13, 41], ⟨35, true, (146321/250000)⟩⟩, ⟨.polynomial 19, [0, 75, 28, 26, 52, 31, 49], ⟨47, true, (8283/25000)⟩⟩, ⟨.polynomial 60, [27, 73, 79, 23, 25, 74, 50], ⟨479, true, (144671/1000000)⟩⟩, ⟨.polynomial 68, [9, 77, 76, 75, 79, 48, 45], ⟨178, true, (197/1250)⟩⟩, ⟨.polynomial 62, [26, 86, 31, 11, 55, 10, 72], ⟨168, true, (3151/15625)⟩⟩, ⟨.polynomial 67, [0, 2, 78, 9, 17, 74, 46], ⟨789, true, (39493/250000)⟩⟩, ⟨.polynomial 48, [24, 8, 87], ⟨34, true, (480861/1000000)⟩⟩]
def state57 : List Endpoint := [⟨34, true, (480861/1000000)⟩, ⟨789, true, (39493/250000)⟩, ⟨168, true, (3151/15625)⟩, ⟨178, true, (197/1250)⟩, ⟨479, true, (144671/1000000)⟩, ⟨47, true, (8283/25000)⟩, ⟨35, true, (146321/250000)⟩, ⟨567, true, (184563/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨34, true, (480861/1000000)⟩, ⟨789, true, (39493/250000)⟩, ⟨168, true, (3151/15625)⟩, ⟨178, true, (197/1250)⟩, ⟨479, true, (144671/1000000)⟩, ⟨47, true, (8283/25000)⟩, ⟨567, true, (184563/1000000)⟩, ⟨357, true, (64317/250000)⟩, ⟨46, true, (6243/31250)⟩, ⟨359, true, (236621/1000000)⟩, ⟨179, true, (23541/250000)⟩, ⟨468, false, (2767/15625)⟩, ⟨368, true, (46623/500000)⟩, ⟨137, true, (266883/1000000)⟩, ⟨17, true, (87997/500000)⟩, ⟨14, true, (216291/500000)⟩, ⟨589, true, (62837/500000)⟩, ⟨148, true, (221661/1000000)⟩, ⟨469, true, (133321/500000)⟩, ⟨345, true, (240319/1000000)⟩, ⟨136, true, (2738/15625)⟩, ⟨36, true, (37617/200000)⟩, ⟨145, true, (34453/100000)⟩, ⟨467, false, (266089/1000000)⟩, ⟨347, true, (402157/1000000)⟩, ⟨39, true, (78309/125000)⟩, ⟨457, true, (15853/100000)⟩, ⟨37, true, (55059/125000)⟩, ⟨578, false, (355757/1000000)⟩, ⟨457, false, (3624/15625)⟩, ⟨347, false, (452089/1000000)⟩, ⟨478, true, (134393/1000000)⟩, ⟨146, false, (92653/250000)⟩, ⟨67, false, (11009/25000)⟩, ⟨146, true, (6433/20000)⟩, ⟨134, false, (657961/1000000)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨348, false, (25788972243/125000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 28, 31, 32, 35, 37, 38, 40, 42, 44, 45, 48, 50, 54, 57, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 25, [58, 14, 46], ⟨15, true, (180997/500000)⟩⟩, ⟨.polynomial 69, [56, 21, 35], ⟨134, true, (294941/500000)⟩⟩, ⟨.polynomial 71, [37, 41, 19], ⟨138, false, (160653/250000)⟩⟩, ⟨.polynomial 78, [58, 55, 21], ⟨349, true, (226321/500000)⟩⟩, ⟨.polynomial 26, [11, 17, 50], ⟨135, true, (617151/1000000)⟩⟩, ⟨.polynomial 63, [37, 16, 7], ⟨148, false, (86509/250000)⟩⟩, ⟨.polynomial 28, [54, 10, 16], ⟨149, true, (66367/200000)⟩⟩, ⟨.polynomial 64, [30, 40], ⟨47, false, (292/625)⟩⟩]
def state58 : List Endpoint := [⟨47, false, (292/625)⟩, ⟨149, true, (66367/200000)⟩, ⟨148, false, (86509/250000)⟩, ⟨135, true, (617151/1000000)⟩, ⟨349, true, (226321/500000)⟩, ⟨138, false, (160653/250000)⟩, ⟨134, true, (294941/500000)⟩, ⟨15, true, (180997/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 30, [7], ⟨13, true, (180997/500000)⟩⟩, ⟨.polynomial 31, [31], ⟨134, false, (65547/100000)⟩⟩, ⟨.polynomial 31, [8], ⟨145, false, (205059/500000)⟩⟩, ⟨.polynomial 32, [30], ⟨135, false, (759681/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨345, false, (382849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 25, 69, 34, 28, 11, 30], ⟨146, true, (82001/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 26, 70, 35, 19, 38, 45], ⟨467, true, (109867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [56, 27, 71, 36, 72, 24, 31], ⟨569, true, (43557/250000)⟩⟩]
def state59 : List Endpoint := [⟨569, true, (43557/250000)⟩, ⟨467, true, (109867/500000)⟩, ⟨146, true, (82001/250000)⟩, ⟨345, false, (382849/1000000)⟩, ⟨135, false, (759681/1000000)⟩, ⟨145, false, (205059/500000)⟩, ⟨134, false, (65547/100000)⟩, ⟨13, true, (180997/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 28, 72, 37, 30, 29, 19], ⟨167, true, (18103/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 3, 37, 72, 13, 10], ⟨469, true, (68397/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [48, 3, 71, 73, 18, 45], ⟨36, true, (23691/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 4, 72, 74, 17, 32], ⟨136, true, (88123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [50, 5, 73, 75, 7, 49], ⟨456, false, (34131/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [51, 6, 74, 76, 11, 69], ⟨146, false, (45833/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [52, 7, 75, 77, 60, 72, 50], ⟨568, false, (305269/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [11, 69, 36, 30, 61, 20], ⟨378, false, (97627/200000)⟩⟩]
def state60 : List Endpoint := [⟨378, false, (97627/200000)⟩, ⟨568, false, (305269/1000000)⟩, ⟨146, false, (45833/125000)⟩, ⟨456, false, (34131/125000)⟩, ⟨136, true, (88123/500000)⟩, ⟨36, true, (23691/125000)⟩, ⟨469, true, (68397/250000)⟩, ⟨167, true, (18103/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 70, 72, 50, 39, 23], ⟨17, true, (180181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [14, 71, 73, 51, 12, 15], ⟨347, false, (445013/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [15, 72, 74, 52, 45, 14], ⟨357, false, (360649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [16, 73, 75, 53, 25, 22], ⟨137, true, (273711/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [17, 74, 76, 54, 17], ⟨457, false, (112059/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [18, 75, 77, 55, 78, 66], ⟨479, false, (104811/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,9, true⟩, [19, 76, 78, 56, 23, 75], ⟨179, true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [68, 0, 35, 79, 31, 22, 56], ⟨37, true, (223689/500000)⟩⟩]
def state61 : List Endpoint := [⟨37, true, (223689/500000)⟩, ⟨179, true, (96337/1000000)⟩, ⟨479, false, (104811/500000)⟩, ⟨457, false, (112059/500000)⟩, ⟨137, true, (273711/1000000)⟩, ⟨357, false, (360649/1000000)⟩, ⟨347, false, (445013/1000000)⟩, ⟨17, true, (180181/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨37, true, (223689/500000)⟩, ⟨179, true, (96337/1000000)⟩, ⟨479, false, (104811/500000)⟩, ⟨457, false, (112059/500000)⟩, ⟨137, true, (273711/1000000)⟩, ⟨357, false, (360649/1000000)⟩, ⟨347, false, (445013/1000000)⟩, ⟨17, true, (180181/1000000)⟩, ⟨378, false, (97627/200000)⟩, ⟨568, false, (305269/1000000)⟩, ⟨146, false, (45833/125000)⟩, ⟨456, false, (34131/125000)⟩, ⟨136, true, (88123/500000)⟩, ⟨36, true, (23691/125000)⟩, ⟨469, true, (68397/250000)⟩, ⟨167, true, (18103/100000)⟩, ⟨569, true, (43557/250000)⟩, ⟨467, true, (109867/500000)⟩, ⟨146, true, (82001/250000)⟩, ⟨345, false, (382849/1000000)⟩, ⟨135, false, (759681/1000000)⟩, ⟨145, false, (205059/500000)⟩, ⟨134, false, (65547/100000)⟩, ⟨13, true, (180997/500000)⟩, ⟨47, false, (292/625)⟩, ⟨148, false, (86509/250000)⟩, ⟨789, true, (39493/250000)⟩, ⟨168, true, (3151/15625)⟩, ⟨178, true, (197/1250)⟩, ⟨479, true, (144671/1000000)⟩, ⟨567, true, (184563/1000000)⟩, ⟨357, true, (64317/250000)⟩, ⟨46, true, (6243/31250)⟩, ⟨14, true, (216291/500000)⟩, ⟨148, true, (221661/1000000)⟩, ⟨145, true, (34453/100000)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨149, false, (211091/500000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 33, 34, 35, 36, 38, 39, 40, 47, 49, 54, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [36, 26, 1, 28, 35, 49, 48], ⟨457, true, (80831/500000)⟩⟩, ⟨.polynomial 50, [14, 33, 55], ⟨34, true, (7536/15625)⟩⟩, ⟨.polynomial 33, [58, 9, 47], ⟨15, true, (366181/1000000)⟩⟩, ⟨.polynomial 70, [57, 15, 21], ⟨134, true, (2389/4000)⟩⟩, ⟨.polynomial 34, [58, 56, 21], ⟨347, true, (202867/500000)⟩⟩, ⟨.polynomial 34, [11, 59, 57], ⟨467, false, (259013/1000000)⟩⟩, ⟨.polynomial 35, [60, 57, 20], ⟨349, true, (114897/250000)⟩⟩, ⟨.polynomial 36, [38, 11, 52], ⟨135, true, (623979/1000000)⟩⟩]
def state62 : List Endpoint := [⟨135, true, (623979/1000000)⟩, ⟨349, true, (114897/250000)⟩, ⟨467, false, (259013/1000000)⟩, ⟨347, true, (202867/500000)⟩, ⟨134, true, (2389/4000)⟩, ⟨15, true, (366181/1000000)⟩, ⟨34, true, (7536/15625)⟩, ⟨457, true, (80831/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 1, [7, 55, 53], ⟨145, true, (173831/500000)⟩⟩, ⟨.polynomial 72, [56, 38, 10], ⟨149, true, (41751/125000)⟩⟩, ⟨.polynomial 52, [55, 40, 25], ⟨156, true, (458593/1000000)⟩⟩, ⟨.polynomial 39, [9, 63, 11, 65, 17], ⟨36, true, (194287/1000000)⟩⟩, ⟨.polynomial 66, [45, 58, 44, 46, 22], ⟨48, true, (23049/100000)⟩⟩, ⟨.polynomial 5, [9, 62, 66, 4, 38], ⟨345, true, (3968/15625)⟩⟩, ⟨.polynomial 79, [9, 63, 67, 13, 33], ⟨478, true, (137829/1000000)⟩⟩, ⟨.polynomial 73, [69, 5, 8, 33, 37], ⟨469, true, (69343/250000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (69343/250000)⟩, ⟨478, true, (137829/1000000)⟩, ⟨345, true, (3968/15625)⟩, ⟨48, true, (23049/100000)⟩, ⟨36, true, (194287/1000000)⟩, ⟨156, true, (458593/1000000)⟩, ⟨149, true, (41751/125000)⟩, ⟨145, true, (173831/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 74, [7, 62, 65, 34, 41], ⟨456, true, (18159/100000)⟩⟩, ⟨.polynomial 74, [8, 63, 66, 35, 28], ⟨148, true, (230131/1000000)⟩⟩, ⟨.polynomial 41, [41, 9, 15, 14, 38], ⟨14, true, (453549/1000000)⟩⟩, ⟨.polynomial 12, [15, 64, 11, 66, 40], ⟨137, true, (27693/100000)⟩⟩, ⟨.polynomial 80, [74, 35, 72, 38, 14], ⟨136, true, (182771/1000000)⟩⟩, ⟨.polynomial 75, [75, 48, 0, 67, 31], ⟨368, true, (97507/1000000)⟩⟩, ⟨.polynomial 65, [5, 49, 68, 11, 32], ⟨568, true, (21619/100000)⟩⟩, ⟨.polynomial 65, [33, 32, 6, 50, 12], ⟨468, false, (82111/500000)⟩⟩]
def state64 : List Endpoint := [⟨468, false, (82111/500000)⟩, ⟨568, true, (21619/100000)⟩, ⟨368, true, (97507/1000000)⟩, ⟨136, true, (182771/1000000)⟩, ⟨137, true, (27693/100000)⟩, ⟨14, true, (453549/1000000)⟩, ⟨148, true, (230131/1000000)⟩, ⟨456, true, (18159/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [24, 69, 80, 4, 29], ⟨17, true, (23347/125000)⟩⟩, ⟨.polynomial 82, [20, 68, 75, 24, 30], ⟨479, true, (146313/1000000)⟩⟩, ⟨.polynomial 76, [73, 69, 0, 71, 29], ⟨179, true, (19861/200000)⟩⟩, ⟨.polynomial 42, [20, 70, 77, 75, 29], ⟨359, true, (122579/500000)⟩⟩, ⟨.polynomial 58, [74, 28, 83, 23, 15, 80, 36], ⟨46, true, (206449/1000000)⟩⟩, ⟨.polynomial 17, [72, 25, 79, 20, 1, 76, 66], ⟨357, true, (262153/1000000)⟩⟩, ⟨.polynomial 45, [72, 21, 73, 48, 46, 77, 67], ⟨567, true, (93609/500000)⟩⟩, ⟨.polynomial 77, [23, 2, 28, 85, 54, 14, 41], ⟨35, true, (155871/250000)⟩⟩]
def state65 : List Endpoint := [⟨35, true, (155871/250000)⟩, ⟨567, true, (93609/500000)⟩, ⟨357, true, (262153/1000000)⟩, ⟨46, true, (206449/1000000)⟩, ⟨359, true, (122579/500000)⟩, ⟨179, true, (19861/200000)⟩, ⟨479, true, (146313/1000000)⟩, ⟨17, true, (23347/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨35, true, (155871/250000)⟩, ⟨567, true, (93609/500000)⟩, ⟨357, true, (262153/1000000)⟩, ⟨46, true, (206449/1000000)⟩, ⟨179, true, (19861/200000)⟩, ⟨17, true, (23347/125000)⟩, ⟨468, false, (82111/500000)⟩, ⟨568, true, (21619/100000)⟩, ⟨368, true, (97507/1000000)⟩, ⟨136, true, (182771/1000000)⟩, ⟨137, true, (27693/100000)⟩, ⟨14, true, (453549/1000000)⟩, ⟨148, true, (230131/1000000)⟩, ⟨469, true, (69343/250000)⟩, ⟨478, true, (137829/1000000)⟩, ⟨345, true, (3968/15625)⟩, ⟨36, true, (194287/1000000)⟩, ⟨156, true, (458593/1000000)⟩, ⟨145, true, (173831/500000)⟩, ⟨135, true, (623979/1000000)⟩, ⟨347, true, (202867/500000)⟩, ⟨134, true, (2389/4000)⟩, ⟨15, true, (366181/1000000)⟩, ⟨457, true, (80831/500000)⟩, ⟨37, true, (223689/500000)⟩, ⟨457, false, (112059/500000)⟩, ⟨347, false, (445013/1000000)⟩, ⟨146, false, (45833/125000)⟩, ⟨456, false, (34131/125000)⟩, ⟨167, true, (18103/100000)⟩, ⟨146, true, (82001/250000)⟩, ⟨135, false, (759681/1000000)⟩, ⟨134, false, (65547/100000)⟩, ⟨13, true, (180997/500000)⟩, ⟨47, false, (292/625)⟩, ⟨168, true, (3151/15625)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨358, false, (426820604703/1000000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨38, false, (506960167827/1000000000000)⟩, ⟨35, false, (809131/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 27, 28, 29, 31, 32, 35, 38, 42, 43, 47, 50, 52, 54, 55, 56, 59, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 19, [0, 46, 22, 20, 33, 23, 31], ⟨47, true, (348931/1000000)⟩⟩, ⟨.polynomial 83, [36, 24, 46, 45, 13, 2, 28], ⟨578, true, (115003/500000)⟩⟩, ⟨.polynomial 61, [39, 29, 17, 37, 50, 11, 19], ⟨348, false, (96261/500000)⟩⟩, ⟨.polynomial 68, [10, 49, 48, 47, 51, 32, 31], ⟨178, true, (20871/125000)⟩⟩, ⟨.polynomial 62, [23, 58, 26, 12, 37, 11, 44], ⟨168, true, (212567/1000000)⟩⟩, ⟨.polynomial 23, [20, 9, 23, 54, 26, 47, 36], ⟨479, true, (18609/125000)⟩⟩, ⟨.polynomial 67, [1, 0, 51, 10, 18, 47, 33], ⟨789, true, (169863/1000000)⟩⟩, ⟨.polynomial 48, [23, 10, 60], ⟨34, true, (61717/125000)⟩⟩]
def state66 : List Endpoint := [⟨34, true, (61717/125000)⟩, ⟨789, true, (169863/1000000)⟩, ⟨479, true, (18609/125000)⟩, ⟨168, true, (212567/1000000)⟩, ⟨178, true, (20871/125000)⟩, ⟨348, false, (96261/500000)⟩, ⟨578, true, (115003/500000)⟩, ⟨47, true, (348931/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 84, [42, 63, 33], ⟨45, false, (299159/500000)⟩⟩, ⟨.polynomial 25, [64, 14, 53], ⟨15, true, (46597/125000)⟩⟩, ⟨.polynomial 69, [63, 19, 40], ⟨134, true, (24151/40000)⟩⟩, ⟨.polynomial 71, [43, 8, 23], ⟨138, false, (617861/1000000)⟩⟩, ⟨.polynomial 78, [65, 62, 25], ⟨349, true, (115843/250000)⟩⟩, ⟨.polynomial 26, [15, 23, 57], ⟨135, true, (632083/1000000)⟩⟩, ⟨.polynomial 63, [41, 20, 9], ⟨148, false, (318319/1000000)⟩⟩, ⟨.polynomial 28, [61, 9, 19], ⟨149, true, (341177/1000000)⟩⟩]
def state67 : List Endpoint := [⟨149, true, (341177/1000000)⟩, ⟨148, false, (318319/1000000)⟩, ⟨135, true, (632083/1000000)⟩, ⟨349, true, (115843/250000)⟩, ⟨138, false, (617861/1000000)⟩, ⟨134, true, (24151/40000)⟩, ⟨15, true, (46597/125000)⟩, ⟨45, false, (299159/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 29, [60, 14, 12], ⟨158, true, (244987/500000)⟩⟩, ⟨.polynomial 30, [7], ⟨13, true, (46597/125000)⟩⟩, ⟨.polynomial 31, [36], ⟨134, false, (326169/500000)⟩⟩, ⟨.polynomial 31, [8], ⟨145, false, (15849/40000)⟩⟩, ⟨.polynomial 32, [35], ⟨135, false, (11657/15625)⟩⟩, ⟨.polynomial 32, [7], ⟨345, false, (367917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [61, 30, 76, 38, 33, 11, 34], ⟨146, true, (170823/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 31, 77, 39, 22, 43, 37], ⟨467, true, (227577/1000000)⟩⟩]
def state68 : List Endpoint := [⟨467, true, (227577/1000000)⟩, ⟨146, true, (170823/500000)⟩, ⟨345, false, (367917/1000000)⟩, ⟨135, false, (11657/15625)⟩, ⟨145, false, (15849/40000)⟩, ⟨134, false, (326169/500000)⟩, ⟨13, true, (46597/125000)⟩, ⟨158, true, (244987/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 32, 78, 40, 29, 34, 20], ⟨167, true, (190949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [6, 2, 34, 78, 6], ⟨136, false, (54423/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 3, 35, 79, 13, 10], ⟨469, true, (291319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [53, 3, 78, 80, 19, 51], ⟨36, true, (49169/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,5, false⟩, [54, 4, 79, 81, 68, 19, 83], ⟨56, false, (288273/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [55, 5, 80, 82, 18, 39], ⟨136, true, (46013/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [56, 6, 81, 83, 8, 55], ⟨456, false, (130489/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [57, 7, 82, 84, 12, 77], ⟨146, false, (45031/125000)⟩⟩]
def state69 : List Endpoint := [⟨146, false, (45031/125000)⟩, ⟨456, false, (130489/500000)⟩, ⟨136, true, (46013/250000)⟩, ⟨56, false, (288273/500000)⟩, ⟨36, true, (49169/250000)⟩, ⟨469, true, (291319/1000000)⟩, ⟨136, false, (54423/250000)⟩, ⟨167, true, (190949/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨146, false, (45031/125000)⟩, ⟨456, false, (130489/500000)⟩, ⟨136, true, (46013/250000)⟩, ⟨56, false, (288273/500000)⟩, ⟨36, true, (49169/250000)⟩, ⟨469, true, (291319/1000000)⟩, ⟨136, false, (54423/250000)⟩, ⟨167, true, (190949/1000000)⟩, ⟨467, true, (227577/1000000)⟩, ⟨146, true, (170823/500000)⟩, ⟨345, false, (367917/1000000)⟩, ⟨135, false, (11657/15625)⟩, ⟨145, false, (15849/40000)⟩, ⟨134, false, (326169/500000)⟩, ⟨13, true, (46597/125000)⟩, ⟨158, true, (244987/500000)⟩, ⟨149, true, (341177/1000000)⟩, ⟨148, false, (318319/1000000)⟩, ⟨135, true, (632083/1000000)⟩, ⟨138, false, (617861/1000000)⟩, ⟨134, true, (24151/40000)⟩, ⟨15, true, (46597/125000)⟩, ⟨34, true, (61717/125000)⟩, ⟨789, true, (169863/1000000)⟩, ⟨479, true, (18609/125000)⟩, ⟨168, true, (212567/1000000)⟩, ⟨178, true, (20871/125000)⟩, ⟨35, true, (155871/250000)⟩, ⟨567, true, (93609/500000)⟩, ⟨357, true, (262153/1000000)⟩, ⟨46, true, (206449/1000000)⟩, ⟨14, true, (453549/1000000)⟩, ⟨148, true, (230131/1000000)⟩, ⟨345, true, (3968/15625)⟩, ⟨145, true, (173831/500000)⟩, ⟨457, true, (80831/500000)⟩, ⟨347, false, (445013/1000000)⟩, ⟨189, false, (578691887807/1000000000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 32, 33, 34, 35, 43, 44, 47, 50, 55, 58, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,8, false⟩, [36, 8, 49, 51, 19, 32, 26], ⟨168, false, (27663/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 43, 45, 36, 23, 28, 15], ⟨37, true, (115003/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [14, 44, 46, 37, 33, 23], ⟨17, true, (3879/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 45, 47, 38, 13, 16], ⟨347, false, (432467/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [16, 46, 48, 39, 37, 15], ⟨357, false, (13449/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 47, 49, 40, 25, 23], ⟨137, true, (145037/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [18, 48, 50, 41, 18], ⟨457, false, (8409/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [19, 49, 51, 42, 39, 22], ⟨178, true, (169019/1000000)⟩⟩]
def state70 : List Endpoint := [⟨178, true, (169019/1000000)⟩, ⟨457, false, (8409/40000)⟩, ⟨137, true, (145037/500000)⟩, ⟨357, false, (13449/40000)⟩, ⟨347, false, (432467/1000000)⟩, ⟨17, true, (3879/20000)⟩, ⟨37, true, (115003/250000)⟩, ⟨168, false, (27663/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,9, true⟩, [20, 50, 52, 43, 24, 49], ⟨179, true, (101907/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [46, 32, 0, 1, 43, 55, 54], ⟨457, true, (671/4000)⟩⟩, ⟨.polynomial 50, [14, 40, 61], ⟨34, true, (3969/8000)⟩⟩, ⟨.polynomial 33, [64, 8, 53], ⟨15, true, (7599/20000)⟩⟩, ⟨.polynomial 70, [63, 14, 21], ⟨134, true, (309349/500000)⟩⟩, ⟨.polynomial 34, [64, 62, 21], ⟨347, true, (413577/1000000)⟩⟩, ⟨.polynomial 34, [10, 65, 63], ⟨467, false, (246467/1000000)⟩⟩, ⟨.polynomial 35, [66, 63, 20], ⟨349, true, (477319/1000000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (477319/1000000)⟩, ⟨467, false, (246467/1000000)⟩, ⟨347, true, (413577/1000000)⟩, ⟨134, true, (309349/500000)⟩, ⟨15, true, (7599/20000)⟩, ⟨34, true, (3969/8000)⟩, ⟨457, true, (671/4000)⟩, ⟨179, true, (101907/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 36, [45, 10, 58], ⟨135, true, (645227/1000000)⟩⟩, ⟨.polynomial 1, [7, 61, 59], ⟨145, true, (283/800)⟩⟩, ⟨.polynomial 72, [62, 42, 9], ⟨149, true, (343779/1000000)⟩⟩, ⟨.polynomial 52, [61, 47, 26], ⟨156, true, (471167/1000000)⟩⟩, ⟨.polynomial 85, [27, 11, 59], ⟨169, true, (6029/15625)⟩⟩, ⟨.polynomial 39, [10, 70, 19, 72, 17], ⟨36, true, (51403/250000)⟩⟩, ⟨.polynomial 40, [9, 71, 73, 16, 18], ⟨136, true, (195427/1000000)⟩⟩, ⟨.polynomial 5, [10, 69, 73, 5, 40], ⟨345, true, (28411/100000)⟩⟩]
def state72 : List Endpoint := [⟨345, true, (28411/100000)⟩, ⟨136, true, (195427/1000000)⟩, ⟨36, true, (51403/250000)⟩, ⟨169, true, (6029/15625)⟩, ⟨156, true, (471167/1000000)⟩, ⟨149, true, (343779/1000000)⟩, ⟨145, true, (283/800)⟩, ⟨135, true, (645227/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨345, true, (28411/100000)⟩, ⟨136, true, (195427/1000000)⟩, ⟨36, true, (51403/250000)⟩, ⟨169, true, (6029/15625)⟩, ⟨156, true, (471167/1000000)⟩, ⟨149, true, (343779/1000000)⟩, ⟨145, true, (283/800)⟩, ⟨135, true, (645227/1000000)⟩, ⟨349, true, (477319/1000000)⟩, ⟨467, false, (246467/1000000)⟩, ⟨347, true, (413577/1000000)⟩, ⟨134, true, (309349/500000)⟩, ⟨15, true, (7599/20000)⟩, ⟨457, true, (671/4000)⟩, ⟨457, false, (8409/40000)⟩, ⟨357, false, (13449/40000)⟩, ⟨347, false, (432467/1000000)⟩, ⟨37, true, (115003/250000)⟩, ⟨168, false, (27663/100000)⟩, ⟨146, false, (45031/125000)⟩, ⟨456, false, (130489/500000)⟩, ⟨56, false, (288273/500000)⟩, ⟨136, false, (54423/250000)⟩, ⟨146, true, (170823/500000)⟩, ⟨135, false, (11657/15625)⟩, ⟨145, false, (15849/40000)⟩, ⟨134, false, (326169/500000)⟩, ⟨13, true, (46597/125000)⟩, ⟨148, false, (318319/1000000)⟩, ⟨168, true, (212567/1000000)⟩, ⟨357, true, (262153/1000000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 20, 22, 23, 24, 25, 27, 30, 33, 35, 36, 37, 38, 41, 49, 53, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 86, [41, 36, 10, 23, 26], ⟨467, true, (229859/1000000)⟩⟩, ⟨.polynomial 74, [7, 36, 38, 24, 29], ⟨456, true, (101583/500000)⟩⟩, ⟨.polynomial 74, [8, 37, 39, 25, 22], ⟨148, true, (49561/200000)⟩⟩, ⟨.polynomial 41, [30, 9, 15, 14, 27], ⟨14, true, (9837/20000)⟩⟩, ⟨.polynomial 87, [31, 27, 0, 5, 30], ⟨16, true, (17129/50000)⟩⟩, ⟨.polynomial 88, [1, 34, 0, 2, 24], ⟨18, true, (525871/1000000)⟩⟩, ⟨.polynomial 12, [17, 40, 13, 42, 31], ⟨137, true, (148331/500000)⟩⟩, ⟨.polynomial 89, [4, 10, 12, 36, 26], ⟨189, true, (468269/1000000)⟩⟩]
def state73 : List Endpoint := [⟨189, true, (468269/1000000)⟩, ⟨137, true, (148331/500000)⟩, ⟨18, true, (525871/1000000)⟩, ⟨16, true, (17129/50000)⟩, ⟨14, true, (9837/20000)⟩, ⟨148, true, (49561/200000)⟩, ⟨456, true, (101583/500000)⟩, ⟨467, true, (229859/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 90, [29, 27, 3, 6, 12], ⟨46, false, (2931/10000)⟩⟩, ⟨.polynomial 91, [4, 44, 51, 32, 27], ⟨46, true, (230029/1000000)⟩⟩, ⟨.polynomial 91, [5, 45, 52, 33, 1], ⟨168, true, (217103/1000000)⟩⟩, ⟨.polynomial 92, [52, 14, 50, 34, 33], ⟨469, true, (62159/200000)⟩⟩, ⟨.polynomial 93, [47, 15, 0, 1, 31], ⟨689, true, (286911/1000000)⟩⟩, ⟨.polynomial 81, [30, 47, 56, 6, 28], ⟨17, true, (13081/62500)⟩⟩, ⟨.polynomial 94, [24, 48, 44, 50, 28], ⟨137, true, (298931/1000000)⟩⟩, ⟨.polynomial 82, [25, 48, 53, 28, 30], ⟨479, true, (32159/200000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (32159/200000)⟩, ⟨137, true, (298931/1000000)⟩, ⟨17, true, (13081/62500)⟩, ⟨689, true, (286911/1000000)⟩, ⟨469, true, (62159/200000)⟩, ⟨168, true, (217103/1000000)⟩, ⟨46, true, (230029/1000000)⟩, ⟨46, false, (2931/10000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 95, [10, 51, 58, 13, 34], ⟨48, true, (260101/1000000)⟩⟩, ⟨.polynomial 96, [11, 4, 59, 9, 48], ⟨168, true, (45947/200000)⟩⟩, ⟨.polynomial 97, [59, 4, 17, 45, 58, 14, 34], ⟨16, true, (348911/1000000)⟩⟩, ⟨.polynomial 98, [55, 21, 4, 9, 29, 0, 45], ⟨67, true, (355929/1000000)⟩⟩, ⟨.polynomial 43, [20, 6, 26, 37, 31, 63, 44], ⟨47, true, (7499/20000)⟩⟩, ⟨.polynomial 99, [3, 0, 56, 7, 18, 1, 40], ⟨78, true, (21519/40000)⟩⟩, ⟨.polynomial 100, [63, 0, 62, 5, 32, 64, 31], ⟨38, true, (114299/250000)⟩⟩, ⟨.polynomial 101, [7, 0, 61, 6, 31, 1, 54], ⟨347, true, (83773/200000)⟩⟩]
def state75 : List Endpoint := [⟨347, true, (83773/200000)⟩, ⟨38, true, (114299/250000)⟩, ⟨78, true, (21519/40000)⟩, ⟨47, true, (7499/20000)⟩, ⟨67, true, (355929/1000000)⟩, ⟨16, true, (348911/1000000)⟩, ⟨168, true, (45947/200000)⟩, ⟨48, true, (260101/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨347, true, (83773/200000)⟩, ⟨38, true, (114299/250000)⟩, ⟨168, true, (45947/200000)⟩, ⟨48, true, (260101/1000000)⟩, ⟨479, true, (32159/200000)⟩, ⟨137, true, (298931/1000000)⟩, ⟨469, true, (62159/200000)⟩, ⟨14, true, (9837/20000)⟩, ⟨148, true, (49561/200000)⟩, ⟨467, false, (246467/1000000)⟩, ⟨37, true, (115003/250000)⟩, ⟨146, false, (45031/125000)⟩, ⟨134, false, (326169/500000)⟩, ⟨89, false, (2644719141/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 6, 7, 8, 9, 12, 20, 21, 33, 41, 43, 50, 55, 56, 59, 60, 64, 66] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 102, [9, 13, 14, 3, 4, 18, 6], ⟨78, false, (136299/250000)⟩⟩, ⟨.polynomial 103, [3, 1, 16, 6, 9, 18, 12], ⟨378, true, (204129/500000)⟩⟩, ⟨.polynomial 104, [1, 14, 0, 9, 3, 18, 10], ⟨37, false, (90661/200000)⟩⟩]
def state76 : List Endpoint := [⟨37, false, (90661/200000)⟩, ⟨378, true, (204129/500000)⟩, ⟨78, false, (136299/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  exact false_of_endpoints (index := areaIndex (0,3,7))
    (l := 13) (u := 0) (low := (115003/250000)) (high := (90661/200000))
    hstate76 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmppm
