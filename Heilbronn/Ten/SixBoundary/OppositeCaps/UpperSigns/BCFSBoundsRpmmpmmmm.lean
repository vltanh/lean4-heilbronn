module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmmm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8878856289/62500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((13079164761/1100000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-74538651/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7424366693/2008000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1896115887031/110440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((57581119561511/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨145, false, (17697211/31375000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (313490625337/2008000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (10472935139699/31375000000000)⟩, ⟨249, true, (738106347/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (17697211/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((17697211/31375000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,1) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (313490625337/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-313490625337/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13677789/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13677789/31375000))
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
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (10472935139699/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-10472935139699/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (738106347/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-738106347/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (320137699773/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-320137699773/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(-1,[234, 57]), (-1,[347, 25]), (1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 1 2 3 7 9
def clause : Clause := [[(-1,[237, 159]), (-1,[379, 125]), (1,[279, 135]), (-1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 67, 72, 70, 20], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 1, [76, 43, 0, 62, 19], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 2, [44, 37, 42, 41, 4], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 3, [58, 34, 56, 36, 11], ⟨148, true, (7023/40000)⟩⟩, ⟨.polynomial 4, [74, 37, 71, 51, 9], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [75, 33, 71, 47, 20], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 6, [78, 48, 73, 4, 13], ⟨13, true, (28299/250000)⟩⟩, ⟨.polynomial 7, [62, 35, 58, 37, 7], ⟨127, true, (32953/250000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (32953/250000)⟩, ⟨13, true, (28299/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (7023/40000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 74, 52, 81, 67, 3, 26], ⟨247, true, (126719/1000000)⟩⟩, ⟨.polynomial 9, [79, 63, 6, 83, 78, 65, 21], ⟨56, true, (25901/200000)⟩⟩, ⟨.polynomial 10, [49, 1, 46, 65, 48, 64, 22], ⟨167, true, (61393/500000)⟩⟩, ⟨.polynomial 11, [50, 63, 46, 66, 48, 65, 23], ⟨169, true, (34487/250000)⟩⟩, ⟨.polynomial 12, [59, 83, 7, 72, 82, 66, 31], ⟨256, true, (6057/62500)⟩⟩, ⟨.polynomial 13, [55, 84, 80, 73, 6, 0, 31], ⟨126, true, (23151/200000)⟩⟩, ⟨.polynomial 14, [61, 0, 47, 74, 56, 68, 20], ⟨256, true, (2391/20000)⟩⟩, ⟨.polynomial 15, [89, 12, 69, 85, 86, 62, 26], ⟨46, true, (21731/200000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (21731/200000)⟩, ⟨256, true, (2391/20000)⟩, ⟨126, true, (23151/200000)⟩, ⟨256, true, (6057/62500)⟩, ⟨169, true, (34487/250000)⟩, ⟨167, true, (61393/500000)⟩, ⟨56, true, (25901/200000)⟩, ⟨247, true, (126719/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 13, 2, 63, 70, 58, 27], ⟨146, true, (929/5000)⟩⟩, ⟨.polynomial 17, [2, 54, 42, 15, 66, 56, 22], ⟨269, true, (5107/50000)⟩⟩, ⟨.polynomial 18, [85, 52, 46, 86, 84, 55, 22], ⟨17, true, (6461/62500)⟩⟩, ⟨.polynomial 19, [78, 46, 53, 70, 76, 47, 24], ⟨279, true, (94623/1000000)⟩⟩, ⟨.polynomial 20, [89, 4, 65], ⟨34, true, (58931/200000)⟩⟩, ⟨.polynomial 21, [5, 84, 50], ⟨48, true, (58931/200000)⟩⟩, ⟨.polynomial 22, [88, 3, 50], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 23, [13, 86, 49], ⟨58, true, (63101/200000)⟩⟩]
def state2 : List Endpoint := [⟨58, true, (63101/200000)⟩, ⟨15, true, (9043/31250)⟩, ⟨48, true, (58931/200000)⟩, ⟨34, true, (58931/200000)⟩, ⟨279, true, (94623/1000000)⟩, ⟨17, true, (6461/62500)⟩, ⟨269, true, (5107/50000)⟩, ⟨146, true, (929/5000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 9, 21], ⟨235, true, (343693/1000000)⟩⟩, ⟨.polynomial 25, [10, 73, 51], ⟨258, true, (6111/20000)⟩⟩, ⟨.polynomial 26, [76, 6, 49], ⟨259, true, (280623/1000000)⟩⟩, ⟨.polynomial 27, [21, 61, 50], ⟨359, true, (358429/1000000)⟩⟩, ⟨.polynomial 28, [67, 64, 17], ⟨137, true, (154393/500000)⟩⟩, ⟨.polynomial 29, [68, 64, 17], ⟨139, true, (80987/250000)⟩⟩, ⟨.polynomial 30, [2, 31], ⟨589, true, (116673/1000000)⟩⟩, ⟨.polynomial 31, [93], ⟨123, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨589, true, (116673/1000000)⟩, ⟨139, true, (80987/250000)⟩, ⟨137, true, (154393/500000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨259, true, (280623/1000000)⟩, ⟨258, true, (6111/20000)⟩, ⟨235, true, (343693/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [9], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 33, [66], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 34, [76], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [51, 71, 99, 104, 11, 76, 59], ⟨568, true, (120967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [51, 64, 17, 102, 54, 53], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 65, 18, 103, 111, 93, 92], ⟨247, true, (101991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 66, 19, 104, 109, 23, 24], ⟨267, true, (20073/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 67, 20, 105, 18, 86, 85], ⟨347, true, (191649/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (191649/1000000)⟩, ⟨267, true, (20073/200000)⟩, ⟨247, true, (101991/500000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (120967/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (191649/1000000)⟩, ⟨267, true, (20073/200000)⟩, ⟨247, true, (101991/500000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (120967/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨123, true, (279/1000)⟩, ⟨589, true, (116673/1000000)⟩, ⟨139, true, (80987/250000)⟩, ⟨137, true, (154393/500000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨259, true, (280623/1000000)⟩, ⟨258, true, (6111/20000)⟩, ⟨235, true, (343693/1000000)⟩, ⟨15, true, (9043/31250)⟩, ⟨48, true, (58931/200000)⟩, ⟨34, true, (58931/200000)⟩, ⟨17, true, (6461/62500)⟩, ⟨269, true, (5107/50000)⟩, ⟨146, true, (929/5000)⟩, ⟨46, true, (21731/200000)⟩, ⟨256, true, (2391/20000)⟩, ⟨169, true, (34487/250000)⟩, ⟨56, true, (25901/200000)⟩, ⟨127, true, (32953/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (7023/40000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (10472935139699/31375000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 28, 30, 32, 34, 35, 36, 37, 40, 42, 43, 44, 45, 49, 50, 51, 52, 53, 54, 55, 58, 61, 62, 63, 67, 68, 70, 71, 72, 73, 74, 75, 76, 79, 81, 82, 83, 85, 86, 87, 88, 90, 91, 93, 94, 95, 98, 103, 105, 106, 110, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 48, 19, 72, 7, 35], ⟨137, false, (294351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [43, 49, 20, 73, 18, 51, 30], ⟨478, true, (133051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 6, 72, 27, 79, 17, 71], ⟨236, true, (119599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [42, 63, 70, 0, 78, 76, 31], ⟨56, true, (5751/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 64, 71, 1, 68, 31, 55], ⟨567, true, (1628/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [44, 65, 72, 2, 31, 16, 54], ⟨167, true, (1031/8000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 36, 29, 3, 80, 13, 22], ⟨16, true, (155369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [44, 62, 8, 4, 73, 66, 5], ⟨468, true, (126467/1000000)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (126467/1000000)⟩, ⟨16, true, (155369/1000000)⟩, ⟨167, true, (1031/8000)⟩, ⟨567, true, (1628/15625)⟩, ⟨56, true, (5751/25000)⟩, ⟨236, true, (119599/1000000)⟩, ⟨478, true, (133051/1000000)⟩, ⟨137, false, (294351/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [44, 62, 28, 5, 22, 65, 17], ⟨568, true, (123011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 30, 65, 69, 86, 85, 83], ⟨26, true, (3179/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 58, 21, 37, 87, 85, 84], ⟨27, true, (121419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 57, 64, 38, 18, 27, 82], ⟨17, true, (141507/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 6, 67, 68, 73, 12], ⟨346, true, (12393/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [12, 7, 68, 69, 75, 65, 64], ⟨456, true, (129061/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [46, 38, 68, 70, 72, 26], ⟨356, true, (141849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 63, 64, 66, 33, 88, 22], ⟨37, true, (65973/200000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (65973/200000)⟩, ⟨356, true, (141849/1000000)⟩, ⟨456, true, (129061/1000000)⟩, ⟨346, true, (12393/125000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨27, true, (121419/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨568, true, (123011/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 64, 65, 67, 38, 12, 9], ⟨67, true, (13637/100000)⟩⟩, ⟨.polynomial 35, [75, 50], ⟨158, true, (322933/1000000)⟩⟩, ⟨.polynomial 36, [90, 6, 66], ⟨15, true, (327507/1000000)⟩⟩, ⟨.polynomial 37, [15, 89, 10], ⟨58, true, (446051/1000000)⟩⟩, ⟨.polynomial 38, [17, 87, 7], ⟨234, true, (311743/1000000)⟩⟩, ⟨.polynomial 39, [88, 84, 13], ⟨248, true, (312467/1000000)⟩⟩, ⟨.polynomial 40, [78, 77, 16], ⟨137, true, (2519/8000)⟩⟩, ⟨.polynomial 41, [18, 69, 67], ⟨569, true, (18137/62500)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (18137/62500)⟩, ⟨137, true, (2519/8000)⟩, ⟨248, true, (312467/1000000)⟩, ⟨234, true, (311743/1000000)⟩, ⟨58, true, (446051/1000000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨158, true, (322933/1000000)⟩, ⟨67, true, (13637/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨569, true, (18137/62500)⟩, ⟨137, true, (2519/8000)⟩, ⟨248, true, (312467/1000000)⟩, ⟨234, true, (311743/1000000)⟩, ⟨58, true, (446051/1000000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨158, true, (322933/1000000)⟩, ⟨67, true, (13637/100000)⟩, ⟨37, true, (65973/200000)⟩, ⟨356, true, (141849/1000000)⟩, ⟨456, true, (129061/1000000)⟩, ⟨346, true, (12393/125000)⟩, ⟨27, true, (121419/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨56, true, (5751/25000)⟩, ⟨236, true, (119599/1000000)⟩, ⟨247, true, (101991/500000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨123, true, (279/1000)⟩, ⟨139, true, (80987/250000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨259, true, (280623/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (10472935139699/31375000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 20, 21, 26, 27, 29, 30, 31, 32, 34, 36, 37, 51, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [58, 43, 20, 9, 26], ⟨36, true, (12879/125000)⟩⟩, ⟨.polynomial 43, [22, 45, 55, 46, 28], ⟨138, true, (120173/1000000)⟩⟩, ⟨.polynomial 44, [50, 0, 48, 47, 21], ⟨358, true, (55051/500000)⟩⟩, ⟨.polynomial 45, [6, 42, 56, 51, 22], ⟨245, true, (100199/500000)⟩⟩, ⟨.polynomial 4, [62, 43, 9, 52, 30], ⟨45, true, (859/4000)⟩⟩, ⟨.polynomial 46, [62, 11, 9, 41, 36], ⟨578, true, (54179/500000)⟩⟩, ⟨.polynomial 47, [26, 42, 11, 7, 32], ⟨17, true, (74179/500000)⟩⟩, ⟨.polynomial 48, [28, 43, 58, 8, 33], ⟨127, true, (74759/500000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (74759/500000)⟩, ⟨17, true, (74179/500000)⟩, ⟨578, true, (54179/500000)⟩, ⟨45, true, (859/4000)⟩, ⟨245, true, (100199/500000)⟩, ⟨358, true, (55051/500000)⟩, ⟨138, true, (120173/1000000)⟩, ⟨36, true, (12879/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [56, 1, 47, 16, 55, 65, 34], ⟨47, true, (172161/1000000)⟩⟩, ⟨.polynomial 50, [44, 12, 31, 5, 32, 62, 35], ⟨249, true, (148783/500000)⟩⟩, ⟨.polynomial 10, [53, 26, 52, 63, 11, 62, 38], ⟨167, true, (17341/125000)⟩⟩, ⟨.polynomial 11, [54, 1, 52, 64, 33, 63, 39], ⟨169, true, (76597/500000)⟩⟩, ⟨.polynomial 15, [73, 21, 64, 70, 25, 60, 39], ⟨46, true, (112371/1000000)⟩⟩, ⟨.polynomial 51, [9, 56, 23, 34, 65, 58, 32], ⟨256, true, (165307/1000000)⟩⟩, ⟨.polynomial 17, [0, 36, 14, 35, 38, 57, 40], ⟨269, true, (45811/250000)⟩⟩, ⟨.polynomial 52, [53, 16, 12, 52, 61, 51, 33], ⟨178, true, (9839/62500)⟩⟩]
def state9 : List Endpoint := [⟨178, true, (9839/62500)⟩, ⟨269, true, (45811/250000)⟩, ⟨256, true, (165307/1000000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨169, true, (76597/500000)⟩, ⟨167, true, (17341/125000)⟩, ⟨249, true, (148783/500000)⟩, ⟨47, true, (172161/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [74, 49, 21, 56, 36, 50, 42], ⟨79, true, (60827/500000)⟩⟩, ⟨.polynomial 20, [16, 4, 28], ⟨34, true, (314547/1000000)⟩⟩, ⟨.polynomial 54, [17, 25, 60], ⟨37, true, (166201/500000)⟩⟩, ⟨.polynomial 22, [76, 12, 55], ⟨15, true, (167179/500000)⟩⟩, ⟨.polynomial 55, [77, 3, 54], ⟨59, true, (153827/500000)⟩⟩, ⟨.polynomial 24, [36, 7, 30], ⟨235, true, (85351/200000)⟩⟩, ⟨.polynomial 56, [72, 14, 58], ⟨125, true, (167759/500000)⟩⟩, ⟨.polynomial 28, [66, 65, 12], ⟨137, true, (40591/125000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (40591/125000)⟩, ⟨125, true, (167759/500000)⟩, ⟨235, true, (85351/200000)⟩, ⟨59, true, (153827/500000)⟩, ⟨15, true, (167179/500000)⟩, ⟨37, true, (166201/500000)⟩, ⟨34, true, (314547/1000000)⟩, ⟨79, true, (60827/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [67, 65, 12], ⟨139, true, (169597/500000)⟩⟩, ⟨.polynomial 57, [61, 19, 9], ⟨158, true, (179391/500000)⟩⟩, ⟨.polynomial 31, [29], ⟨123, true, (311743/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (167179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 37, 42, 27, 84, 3, 63], ⟨169, true, (78807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [46, 71, 36, 28, 33, 26, 23], ⟨568, true, (38039/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 66, 23, 87, 91, 26, 83], ⟨247, true, (6643/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [62, 67, 24, 88, 13, 79, 78], ⟨347, true, (48613/250000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (48613/250000)⟩, ⟨247, true, (6643/31250)⟩, ⟨568, true, (38039/250000)⟩, ⟨169, true, (78807/500000)⟩, ⟨13, true, (167179/500000)⟩, ⟨123, true, (311743/1000000)⟩, ⟨158, true, (179391/500000)⟩, ⟨139, true, (169597/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [63, 68, 25, 89, 4, 58], ⟨137, false, (145591/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [64, 69, 26, 90, 37, 7], ⟨578, true, (11341/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 4, 89, 48, 96, 12, 88], ⟨236, true, (32103/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 69, 18, 92, 48, 21, 20], ⟨267, true, (124933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 47, 88, 1, 96, 94, 31], ⟨56, true, (231827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 48, 89, 2, 49, 18, 28], ⟨67, true, (161021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 49, 90, 3, 15, 83, 77], ⟨156, true, (21623/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [66, 48, 25, 4, 41, 85, 77], ⟨468, true, (134343/1000000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (134343/1000000)⟩, ⟨156, true, (21623/62500)⟩, ⟨67, true, (161021/1000000)⟩, ⟨56, true, (231827/1000000)⟩, ⟨267, true, (124933/1000000)⟩, ⟨236, true, (32103/250000)⟩, ⟨578, true, (11341/100000)⟩, ⟨137, false, (145591/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (134343/1000000)⟩, ⟨156, true, (21623/62500)⟩, ⟨67, true, (161021/1000000)⟩, ⟨56, true, (231827/1000000)⟩, ⟨267, true, (124933/1000000)⟩, ⟨236, true, (32103/250000)⟩, ⟨578, true, (11341/100000)⟩, ⟨137, false, (145591/250000)⟩, ⟨347, true, (48613/250000)⟩, ⟨247, true, (6643/31250)⟩, ⟨568, true, (38039/250000)⟩, ⟨169, true, (78807/500000)⟩, ⟨13, true, (167179/500000)⟩, ⟨123, true, (311743/1000000)⟩, ⟨137, true, (40591/125000)⟩, ⟨125, true, (167759/500000)⟩, ⟨59, true, (153827/500000)⟩, ⟨15, true, (167179/500000)⟩, ⟨178, true, (9839/62500)⟩, ⟨269, true, (45811/250000)⟩, ⟨256, true, (165307/1000000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨167, true, (17341/125000)⟩, ⟨358, true, (55051/500000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 24, 25, 26, 27, 29, 37, 40, 49, 53, 57, 58, 59, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 1, 47, 25, 60, 12], ⟨36, true, (110311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [32, 41, 15, 31, 65, 63, 62], ⟨27, true, (61443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [33, 42, 16, 32, 14, 19], ⟨17, true, (159351/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [34, 43, 17, 33, 16, 18], ⟨127, true, (157381/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 26, 50, 51, 54, 12], ⟨346, true, (10067/100000)⟩⟩, ⟨.polynomial 58, [4, 7, 51], ⟨37, true, (91083/250000)⟩⟩, ⟨.polynomial 36, [65, 3, 46], ⟨15, true, (345351/1000000)⟩⟩, ⟨.polynomial 37, [10, 64, 17], ⟨58, true, (476983/1000000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (476983/1000000)⟩, ⟨15, true, (345351/1000000)⟩, ⟨37, true, (91083/250000)⟩, ⟨346, true, (10067/100000)⟩, ⟨127, true, (157381/1000000)⟩, ⟨17, true, (159351/1000000)⟩, ⟨27, true, (61443/500000)⟩, ⟨36, true, (110311/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [13, 62, 3], ⟨234, true, (161041/500000)⟩⟩, ⟨.polynomial 59, [14, 13, 55], ⟨237, true, (69269/200000)⟩⟩, ⟨.polynomial 60, [15, 29, 55], ⟨239, true, (25291/62500)⟩⟩, ⟨.polynomial 39, [65, 63, 11], ⟨248, true, (320343/1000000)⟩⟩, ⟨.polynomial 61, [65, 8, 52], ⟨125, true, (343381/1000000)⟩⟩, ⟨.polynomial 62, [60, 58, 24], ⟨139, true, (171807/500000)⟩⟩, ⟨.polynomial 63, [54, 20, 32], ⟨158, true, (181917/500000)⟩⟩, ⟨.polynomial 64, [27, 61, 9, 62, 22], ⟨36, true, (13947/125000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (13947/125000)⟩, ⟨158, true, (181917/500000)⟩, ⟨139, true, (171807/500000)⟩, ⟨125, true, (343381/1000000)⟩, ⟨248, true, (320343/1000000)⟩, ⟨239, true, (25291/62500)⟩, ⟨237, true, (69269/200000)⟩, ⟨234, true, (161041/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [29, 39, 72, 64, 48], ⟨138, true, (131297/1000000)⟩⟩, ⟨.polynomial 44, [68, 0, 66, 65, 46], ⟨358, true, (14001/125000)⟩⟩, ⟨.polynomial 45, [9, 61, 73, 69, 47], ⟨245, true, (204399/1000000)⟩⟩, ⟨.polynomial 4, [79, 62, 12, 70, 50], ⟨45, true, (13579/62500)⟩⟩, ⟨.polynomial 46, [79, 5, 12, 60, 55], ⟨578, true, (1481/12500)⟩⟩, ⟨.polynomial 47, [33, 61, 14, 35, 52], ⟨17, true, (5107/31250)⟩⟩, ⟨.polynomial 48, [35, 62, 9, 36, 53], ⟨127, true, (80147/500000)⟩⟩, ⟨.polynomial 65, [70, 39, 68, 16, 9, 26, 59], ⟨169, true, (16017/100000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (16017/100000)⟩, ⟨127, true, (80147/500000)⟩, ⟨17, true, (5107/31250)⟩, ⟨578, true, (1481/12500)⟩, ⟨45, true, (13579/62500)⟩, ⟨245, true, (204399/1000000)⟩, ⟨358, true, (14001/125000)⟩, ⟨138, true, (131297/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [75, 2, 67, 18, 74, 83, 55], ⟨47, true, (37051/200000)⟩⟩, ⟨.polynomial 10, [72, 34, 71, 80, 39, 79, 58], ⟨167, true, (8833/62500)⟩⟩, ⟨.polynomial 13, [74, 52, 19, 31, 38, 46, 62], ⟨126, true, (194203/1000000)⟩⟩, ⟨.polynomial 14, [78, 0, 70, 32, 75, 81, 56], ⟨256, true, (86237/500000)⟩⟩, ⟨.polynomial 19, [18, 67, 72, 15, 17, 68, 59], ⟨279, true, (58059/500000)⟩⟩, ⟨.polynomial 52, [71, 43, 11, 70, 78, 69, 57], ⟨178, true, (80499/500000)⟩⟩, ⟨.polynomial 53, [90, 67, 23, 74, 42, 68, 61], ⟨79, true, (401/3125)⟩⟩, ⟨.polynomial 20, [15, 52, 26], ⟨34, true, (324617/1000000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (324617/1000000)⟩, ⟨79, true, (401/3125)⟩, ⟨178, true, (80499/500000)⟩, ⟨279, true, (58059/500000)⟩, ⟨256, true, (86237/500000)⟩, ⟨126, true, (194203/1000000)⟩, ⟨167, true, (8833/62500)⟩, ⟨47, true, (37051/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨34, true, (324617/1000000)⟩, ⟨79, true, (401/3125)⟩, ⟨178, true, (80499/500000)⟩, ⟨279, true, (58059/500000)⟩, ⟨256, true, (86237/500000)⟩, ⟨167, true, (8833/62500)⟩, ⟨47, true, (37051/200000)⟩, ⟨169, true, (16017/100000)⟩, ⟨127, true, (80147/500000)⟩, ⟨17, true, (5107/31250)⟩, ⟨578, true, (1481/12500)⟩, ⟨45, true, (13579/62500)⟩, ⟨245, true, (204399/1000000)⟩, ⟨358, true, (14001/125000)⟩, ⟨36, true, (13947/125000)⟩, ⟨248, true, (320343/1000000)⟩, ⟨234, true, (161041/500000)⟩, ⟨58, true, (476983/1000000)⟩, ⟨346, true, (10067/100000)⟩, ⟨27, true, (61443/500000)⟩, ⟨67, true, (161021/1000000)⟩, ⟨56, true, (231827/1000000)⟩, ⟨236, true, (32103/250000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 23, 24, 27, 30, 34, 35, 37, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [14, 20, 46], ⟨37, true, (365597/1000000)⟩⟩, ⟨.polynomial 22, [60, 10, 41], ⟨15, true, (21839/62500)⟩⟩, ⟨.polynomial 55, [61, 3, 40], ⟨59, true, (3929/12500)⟩⟩, ⟨.polynomial 24, [25, 7, 28], ⟨235, true, (88547/200000)⟩⟩, ⟨.polynomial 56, [57, 12, 44], ⟨125, true, (173147/500000)⟩⟩, ⟨.polynomial 26, [58, 8, 43], ⟨259, true, (151059/500000)⟩⟩, ⟨.polynomial 28, [53, 52, 11], ⟨137, true, (10229/31250)⟩⟩, ⟨.polynomial 29, [54, 52, 14], ⟨139, true, (34617/100000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (34617/100000)⟩, ⟨137, true, (10229/31250)⟩, ⟨259, true, (151059/500000)⟩, ⟨125, true, (173147/500000)⟩, ⟨235, true, (88547/200000)⟩, ⟨59, true, (3929/12500)⟩, ⟨15, true, (21839/62500)⟩, ⟨37, true, (365597/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [48, 18, 10], ⟨158, true, (186239/500000)⟩⟩, ⟨.polynomial 31, [25], ⟨123, true, (161041/500000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (21839/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [38, 57, 31, 25, 28, 24, 21], ⟨568, true, (39997/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [47, 52, 21, 71, 75, 24, 67], ⟨247, true, (107237/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 53, 22, 72, 13, 64, 63], ⟨347, true, (195871/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [49, 54, 23, 73, 3, 45], ⟨137, false, (580241/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [50, 55, 24, 74, 32, 6], ⟨578, true, (59849/500000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (59849/500000)⟩, ⟨137, false, (580241/1000000)⟩, ⟨347, true, (195871/1000000)⟩, ⟨247, true, (107237/500000)⟩, ⟨568, true, (39997/250000)⟩, ⟨13, true, (21839/62500)⟩, ⟨123, true, (161041/500000)⟩, ⟨158, true, (186239/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 4, 73, 37, 80, 12, 72], ⟨236, true, (32527/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 35, 71, 0, 79, 77, 28], ⟨56, true, (58107/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 36, 72, 1, 37, 17, 24], ⟨67, true, (169381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [51, 44, 23, 2, 34, 68, 61], ⟨468, true, (135827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [51, 60, 13, 50, 84, 82, 81], ⟨27, true, (61563/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [52, 61, 14, 51, 10, 19], ⟨17, true, (10473/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [53, 62, 15, 52, 12, 17], ⟨127, true, (81749/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 28, 69, 70, 12, 22], ⟨36, true, (57301/500000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (57301/500000)⟩, ⟨127, true, (81749/500000)⟩, ⟨17, true, (10473/62500)⟩, ⟨27, true, (61563/500000)⟩, ⟨468, true, (135827/1000000)⟩, ⟨67, true, (169381/1000000)⟩, ⟨56, true, (58107/250000)⟩, ⟨236, true, (32527/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 29, 70, 71, 74, 10], ⟨346, true, (50633/500000)⟩⟩, ⟨.polynomial 58, [1, 6, 71], ⟨37, true, (376983/1000000)⟩⟩, ⟨.polynomial 36, [85, 4, 66], ⟨15, true, (11049/31250)⟩⟩, ⟨.polynomial 37, [9, 84, 15], ⟨58, true, (60677/125000)⟩⟩, ⟨.polynomial 38, [11, 82, 3], ⟨234, true, (162187/500000)⟩⟩, ⟨.polynomial 39, [83, 81, 9], ⟨248, true, (321827/1000000)⟩⟩, ⟨.polynomial 61, [83, 7, 70], ⟨125, true, (174749/500000)⟩⟩, ⟨.polynomial 63, [71, 15, 33], ⟨158, true, (5839/15625)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (5839/15625)⟩, ⟨125, true, (174749/500000)⟩, ⟨248, true, (321827/1000000)⟩, ⟨234, true, (162187/500000)⟩, ⟨58, true, (60677/125000)⟩, ⟨15, true, (11049/31250)⟩, ⟨37, true, (376983/1000000)⟩, ⟨346, true, (50633/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨158, true, (5839/15625)⟩, ⟨125, true, (174749/500000)⟩, ⟨248, true, (321827/1000000)⟩, ⟨234, true, (162187/500000)⟩, ⟨58, true, (60677/125000)⟩, ⟨15, true, (11049/31250)⟩, ⟨37, true, (376983/1000000)⟩, ⟨346, true, (50633/500000)⟩, ⟨27, true, (61563/500000)⟩, ⟨67, true, (169381/1000000)⟩, ⟨56, true, (58107/250000)⟩, ⟨236, true, (32527/250000)⟩, ⟨137, false, (580241/1000000)⟩, ⟨247, true, (107237/500000)⟩, ⟨13, true, (21839/62500)⟩, ⟨123, true, (161041/500000)⟩, ⟨139, true, (34617/100000)⟩, ⟨137, true, (10229/31250)⟩, ⟨259, true, (151059/500000)⟩, ⟨59, true, (3929/12500)⟩, ⟨256, true, (86237/500000)⟩, ⟨358, true, (14001/125000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 14, 15, 17, 19, 21, 22, 24, 25, 26, 29, 36, 45, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 64, [14, 45, 6, 46, 12], ⟨36, true, (116427/1000000)⟩⟩, ⟨.polynomial 43, [16, 22, 56, 48, 32], ⟨138, true, (16703/125000)⟩⟩, ⟨.polynomial 44, [52, 0, 50, 49, 30], ⟨358, true, (56203/500000)⟩⟩, ⟨.polynomial 45, [6, 45, 57, 53, 31], ⟨245, true, (102643/500000)⟩⟩, ⟨.polynomial 4, [63, 46, 9, 54, 34], ⟨45, true, (109211/500000)⟩⟩, ⟨.polynomial 46, [63, 5, 9, 44, 39], ⟨578, true, (60529/500000)⟩⟩, ⟨.polynomial 47, [20, 45, 11, 23, 36], ⟨17, true, (33823/200000)⟩⟩, ⟨.polynomial 48, [22, 46, 8, 24, 37], ⟨127, true, (82347/500000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (82347/500000)⟩, ⟨17, true, (33823/200000)⟩, ⟨578, true, (60529/500000)⟩, ⟨45, true, (109211/500000)⟩, ⟨245, true, (102643/500000)⟩, ⟨358, true, (56203/500000)⟩, ⟨138, true, (16703/125000)⟩, ⟨36, true, (116427/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [54, 27, 52, 13, 24, 18, 43], ⟨169, true, (162663/1000000)⟩⟩, ⟨.polynomial 49, [59, 2, 51, 15, 58, 67, 39], ⟨47, true, (47521/250000)⟩⟩, ⟨.polynomial 10, [56, 23, 55, 64, 27, 63, 42], ⟨167, true, (70981/500000)⟩⟩, ⟨.polynomial 13, [58, 36, 16, 22, 25, 31, 46], ⟨126, true, (20179/100000)⟩⟩, ⟨.polynomial 14, [62, 0, 54, 23, 59, 65, 40], ⟨256, true, (17443/100000)⟩⟩, ⟨.polynomial 17, [0, 29, 36, 28, 31, 59, 43], ⟨269, true, (103791/500000)⟩⟩, ⟨.polynomial 52, [55, 31, 11, 54, 62, 53, 41], ⟨178, true, (161909/1000000)⟩⟩, ⟨.polynomial 53, [74, 51, 20, 58, 29, 52, 45], ⟨79, true, (130791/1000000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (130791/1000000)⟩, ⟨178, true, (161909/1000000)⟩, ⟨269, true, (103791/500000)⟩, ⟨256, true, (17443/100000)⟩, ⟨126, true, (20179/100000)⟩, ⟨167, true, (70981/500000)⟩, ⟨47, true, (47521/250000)⟩, ⟨169, true, (162663/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [15, 38, 23], ⟨34, true, (20629/62500)⟩⟩, ⟨.polynomial 54, [16, 26, 62], ⟨37, true, (47351/125000)⟩⟩, ⟨.polynomial 22, [76, 11, 57], ⟨15, true, (71023/200000)⟩⟩, ⟨.polynomial 55, [77, 3, 56], ⟨59, true, (316791/1000000)⟩⟩, ⟨.polynomial 24, [31, 7, 44], ⟨235, true, (446387/1000000)⟩⟩, ⟨.polynomial 56, [73, 13, 60], ⟨125, true, (175347/500000)⟩⟩, ⟨.polynomial 28, [68, 67, 11], ⟨137, true, (163981/500000)⟩⟩, ⟨.polynomial 29, [69, 67, 14], ⟨139, true, (348663/1000000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (348663/1000000)⟩, ⟨137, true, (163981/500000)⟩, ⟨125, true, (175347/500000)⟩, ⟨235, true, (446387/1000000)⟩, ⟨59, true, (316791/1000000)⟩, ⟨15, true, (71023/200000)⟩, ⟨37, true, (47351/125000)⟩, ⟨34, true, (20629/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [63, 18, 9], ⟨158, true, (375967/1000000)⟩⟩, ⟨.polynomial 31, [28], ⟨123, true, (162187/500000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (71023/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [53, 72, 36, 26, 31, 24, 21], ⟨568, true, (32363/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 67, 21, 86, 90, 24, 82], ⟨247, true, (107539/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 68, 22, 87, 54, 16, 17], ⟨267, true, (16807/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [64, 69, 23, 88, 13, 80, 79], ⟨347, true, (98319/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [65, 70, 24, 89, 4, 61], ⟨137, false, (579439/1000000)⟩⟩]
def state24 : List Endpoint := [⟨137, false, (579439/1000000)⟩, ⟨347, true, (98319/500000)⟩, ⟨267, true, (16807/125000)⟩, ⟨247, true, (107539/500000)⟩, ⟨568, true, (32363/200000)⟩, ⟨13, true, (71023/200000)⟩, ⟨123, true, (162187/500000)⟩, ⟨158, true, (375967/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [66, 71, 25, 90, 36, 7], ⟨578, true, (60689/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 5, 89, 43, 96, 12, 88], ⟨236, true, (26099/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 41, 87, 0, 95, 93, 29], ⟨56, true, (116341/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 42, 88, 1, 43, 17, 25], ⟨67, true, (172393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [67, 60, 23, 2, 38, 84, 77], ⟨468, true, (68053/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [67, 76, 14, 66, 100, 98, 97], ⟨27, true, (7699/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [68, 77, 15, 67, 11, 19], ⟨17, true, (85277/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [69, 78, 16, 68, 13, 17], ⟨127, true, (82819/500000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (82819/500000)⟩, ⟨17, true, (85277/500000)⟩, ⟨27, true, (7699/62500)⟩, ⟨468, true, (68053/500000)⟩, ⟨67, true, (172393/1000000)⟩, ⟨56, true, (116341/500000)⟩, ⟨236, true, (26099/200000)⟩, ⟨578, true, (60689/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨127, true, (82819/500000)⟩, ⟨17, true, (85277/500000)⟩, ⟨27, true, (7699/62500)⟩, ⟨468, true, (68053/500000)⟩, ⟨67, true, (172393/1000000)⟩, ⟨56, true, (116341/500000)⟩, ⟨236, true, (26099/200000)⟩, ⟨578, true, (60689/500000)⟩, ⟨137, false, (579439/1000000)⟩, ⟨347, true, (98319/500000)⟩, ⟨267, true, (16807/125000)⟩, ⟨247, true, (107539/500000)⟩, ⟨568, true, (32363/200000)⟩, ⟨13, true, (71023/200000)⟩, ⟨123, true, (162187/500000)⟩, ⟨139, true, (348663/1000000)⟩, ⟨137, true, (163981/500000)⟩, ⟨59, true, (316791/1000000)⟩, ⟨37, true, (47351/125000)⟩, ⟨178, true, (161909/1000000)⟩, ⟨269, true, (103791/500000)⟩, ⟨256, true, (17443/100000)⟩, ⟨167, true, (70981/500000)⟩, ⟨358, true, (56203/500000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 25, 26, 27, 29, 37, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 22, 47, 48, 13, 18], ⟨36, true, (58897/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 23, 48, 49, 52, 10], ⟨346, true, (101529/1000000)⟩⟩, ⟨.polynomial 58, [1, 6, 49], ⟨37, true, (383187/1000000)⟩⟩, ⟨.polynomial 36, [63, 4, 44], ⟨15, true, (178277/500000)⟩⟩, ⟨.polynomial 37, [9, 62, 16], ⟨58, true, (487497/1000000)⟩⟩, ⟨.polynomial 38, [11, 60, 3], ⟨234, true, (10157/31250)⟩⟩, ⟨.polynomial 59, [12, 16, 53], ⟨237, true, (357951/1000000)⟩⟩, ⟨.polynomial 60, [13, 27, 53], ⟨239, true, (431077/1000000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (431077/1000000)⟩, ⟨237, true, (357951/1000000)⟩, ⟨234, true, (10157/31250)⟩, ⟨58, true, (487497/1000000)⟩, ⟨15, true, (178277/500000)⟩, ⟨37, true, (383187/1000000)⟩, ⟨346, true, (101529/1000000)⟩, ⟨36, true, (58897/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 39, [63, 61, 11], ⟨248, true, (161053/500000)⟩⟩, ⟨.polynomial 61, [63, 9, 50], ⟨125, true, (175819/500000)⟩⟩, ⟨.polynomial 63, [51, 17, 29], ⟨158, true, (376287/1000000)⟩⟩, ⟨.polynomial 64, [24, 58, 8, 59, 19], ⟨36, true, (118497/1000000)⟩⟩, ⟨.polynomial 43, [26, 35, 69, 61, 45], ⟨138, true, (134137/1000000)⟩⟩, ⟨.polynomial 44, [65, 0, 63, 62, 43], ⟨358, true, (56247/500000)⟩⟩, ⟨.polynomial 45, [8, 58, 70, 66, 44], ⟨245, true, (205537/1000000)⟩⟩, ⟨.polynomial 4, [76, 59, 11, 67, 47], ⟨45, true, (218843/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (218843/1000000)⟩, ⟨245, true, (205537/1000000)⟩, ⟨358, true, (56247/500000)⟩, ⟨138, true, (134137/1000000)⟩, ⟨36, true, (118497/1000000)⟩, ⟨158, true, (376287/1000000)⟩, ⟨125, true, (175819/500000)⟩, ⟨248, true, (161053/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [76, 5, 11, 57, 52], ⟨578, true, (30429/250000)⟩⟩, ⟨.polynomial 47, [30, 58, 13, 33, 49], ⟨17, true, (42773/250000)⟩⟩, ⟨.polynomial 48, [32, 59, 8, 34, 50], ⟨127, true, (165991/1000000)⟩⟩, ⟨.polynomial 65, [67, 36, 65, 15, 34, 24, 56], ⟨169, true, (41001/250000)⟩⟩, ⟨.polynomial 49, [72, 2, 64, 17, 71, 80, 52], ⟨47, true, (192337/1000000)⟩⟩, ⟨.polynomial 10, [69, 32, 68, 77, 37, 76, 55], ⟨167, true, (17767/125000)⟩⟩, ⟨.polynomial 13, [71, 49, 18, 28, 35, 43, 59], ⟨126, true, (204303/1000000)⟩⟩, ⟨.polynomial 14, [75, 0, 67, 29, 72, 78, 53], ⟨256, true, (17501/100000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (17501/100000)⟩, ⟨126, true, (204303/1000000)⟩, ⟨167, true, (17767/125000)⟩, ⟨47, true, (192337/1000000)⟩, ⟨169, true, (41001/250000)⟩, ⟨127, true, (165991/1000000)⟩, ⟨17, true, (42773/250000)⟩, ⟨578, true, (30429/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [17, 64, 69, 14, 16, 65, 56], ⟨279, true, (121029/1000000)⟩⟩, ⟨.polynomial 52, [68, 41, 11, 67, 75, 66, 54], ⟨178, true, (10133/62500)⟩⟩, ⟨.polynomial 53, [87, 64, 22, 71, 39, 65, 58], ⟨79, true, (131711/1000000)⟩⟩, ⟨.polynomial 20, [15, 51, 25], ⟨34, true, (332397/1000000)⟩⟩, ⟨.polynomial 54, [16, 32, 75], ⟨37, true, (38389/100000)⟩⟩, ⟨.polynomial 22, [89, 11, 70], ⟨15, true, (89273/250000)⟩⟩, ⟨.polynomial 55, [90, 3, 69], ⟨59, true, (317711/1000000)⟩⟩, ⟨.polynomial 24, [37, 7, 57], ⟨235, true, (223677/500000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (223677/500000)⟩, ⟨59, true, (317711/1000000)⟩, ⟨15, true, (89273/250000)⟩, ⟨37, true, (38389/100000)⟩, ⟨34, true, (332397/1000000)⟩, ⟨79, true, (131711/1000000)⟩, ⟨178, true, (10133/62500)⟩, ⟨279, true, (121029/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [86, 13, 73], ⟨125, true, (351991/1000000)⟩⟩, ⟨.polynomial 26, [87, 8, 72], ⟨259, true, (307029/1000000)⟩⟩, ⟨.polynomial 28, [82, 81, 12], ⟨137, true, (41017/125000)⟩⟩, ⟨.polynomial 29, [83, 81, 15], ⟨139, true, (87501/250000)⟩⟩, ⟨.polynomial 57, [77, 19, 10], ⟨158, true, (94211/250000)⟩⟩, ⟨.polynomial 31, [31], ⟨123, true, (10157/31250)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (89273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [67, 86, 43, 27, 34, 25, 22], ⟨568, true, (81139/500000)⟩⟩]
def state30 : List Endpoint := [⟨568, true, (81139/500000)⟩, ⟨13, true, (89273/250000)⟩, ⟨123, true, (10157/31250)⟩, ⟨158, true, (94211/250000)⟩, ⟨139, true, (87501/250000)⟩, ⟨137, true, (41017/125000)⟩, ⟨259, true, (307029/1000000)⟩, ⟨125, true, (351991/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨568, true, (81139/500000)⟩, ⟨13, true, (89273/250000)⟩, ⟨123, true, (10157/31250)⟩, ⟨158, true, (94211/250000)⟩, ⟨139, true, (87501/250000)⟩, ⟨137, true, (41017/125000)⟩, ⟨259, true, (307029/1000000)⟩, ⟨125, true, (351991/1000000)⟩, ⟨235, true, (223677/500000)⟩, ⟨59, true, (317711/1000000)⟩, ⟨15, true, (89273/250000)⟩, ⟨37, true, (38389/100000)⟩, ⟨34, true, (332397/1000000)⟩, ⟨178, true, (10133/62500)⟩, ⟨256, true, (17501/100000)⟩, ⟨167, true, (17767/125000)⟩, ⟨47, true, (192337/1000000)⟩, ⟨17, true, (42773/250000)⟩, ⟨45, true, (218843/1000000)⟩, ⟨245, true, (205537/1000000)⟩, ⟨358, true, (56247/500000)⟩, ⟨248, true, (161053/500000)⟩, ⟨58, true, (487497/1000000)⟩, ⟨346, true, (101529/1000000)⟩, ⟨27, true, (7699/62500)⟩, ⟨56, true, (116341/500000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 22, 24, 25, 26, 31, 35, 38, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 43, 17, 62, 66, 19, 58], ⟨247, true, (215277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [39, 44, 18, 63, 13, 55, 54], ⟨347, true, (196967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [40, 45, 19, 64, 3, 36], ⟨137, false, (14479/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [41, 46, 20, 65, 25, 6], ⟨578, true, (24359/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [41, 4, 64, 29, 71, 12, 63], ⟨236, true, (65299/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 28, 62, 0, 70, 68, 23], ⟨56, true, (232773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 29, 63, 1, 30, 17, 22], ⟨67, true, (43401/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [42, 35, 21, 2, 28, 59, 52], ⟨468, true, (136159/1000000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (136159/1000000)⟩, ⟨67, true, (43401/250000)⟩, ⟨56, true, (232773/1000000)⟩, ⟨236, true, (65299/500000)⟩, ⟨578, true, (24359/200000)⟩, ⟨137, false, (14479/25000)⟩, ⟨347, true, (196967/1000000)⟩, ⟨247, true, (215277/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 51, 13, 41, 75, 73, 72], ⟨27, true, (77/625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [43, 52, 14, 42, 10, 19], ⟨17, true, (85787/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [44, 53, 15, 43, 12, 17], ⟨127, true, (83131/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 26, 60, 61, 12, 22], ⟨36, true, (14873/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 27, 61, 62, 65, 10], ⟨346, true, (101631/1000000)⟩⟩, ⟨.polynomial 58, [1, 6, 62], ⟨37, true, (96397/250000)⟩⟩, ⟨.polynomial 36, [76, 4, 57], ⟨15, true, (178787/500000)⟩⟩, ⟨.polynomial 37, [9, 75, 15], ⟨58, true, (488051/1000000)⟩⟩]
def state32 : List Endpoint := [⟨58, true, (488051/1000000)⟩, ⟨15, true, (178787/500000)⟩, ⟨37, true, (96397/250000)⟩, ⟨346, true, (101631/1000000)⟩, ⟨36, true, (14873/125000)⟩, ⟨127, true, (83131/500000)⟩, ⟨17, true, (85787/500000)⟩, ⟨27, true, (77/625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [11, 73, 3], ⟨234, true, (325229/1000000)⟩⟩, ⟨.polynomial 39, [74, 72, 9], ⟨248, true, (322159/1000000)⟩⟩, ⟨.polynomial 61, [74, 7, 61], ⟨125, true, (176131/500000)⟩⟩, ⟨.polynomial 63, [62, 15, 32], ⟨158, true, (376923/1000000)⟩⟩, ⟨.polynomial 64, [21, 69, 6, 70, 17], ⟨36, true, (119257/1000000)⟩⟩, ⟨.polynomial 43, [23, 41, 80, 72, 56], ⟨138, true, (2098/15625)⟩⟩, ⟨.polynomial 44, [76, 0, 74, 73, 54], ⟨358, true, (112517/1000000)⟩⟩, ⟨.polynomial 45, [6, 69, 81, 77, 55], ⟨245, true, (205617/1000000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (205617/1000000)⟩, ⟨358, true, (112517/1000000)⟩, ⟨138, true, (2098/15625)⟩, ⟨36, true, (119257/1000000)⟩, ⟨158, true, (376923/1000000)⟩, ⟨125, true, (176131/500000)⟩, ⟨248, true, (322159/1000000)⟩, ⟨234, true, (325229/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [87, 70, 9, 78, 58], ⟨45, true, (109493/500000)⟩⟩, ⟨.polynomial 46, [87, 5, 9, 68, 63], ⟨578, true, (30471/250000)⟩⟩, ⟨.polynomial 47, [27, 69, 11, 31, 60], ⟨17, true, (34351/200000)⟩⟩, ⟨.polynomial 48, [29, 70, 8, 32, 61], ⟨127, true, (41591/250000)⟩⟩, ⟨.polynomial 65, [78, 37, 76, 13, 32, 22, 67], ⟨169, true, (82301/500000)⟩⟩, ⟨.polynomial 49, [83, 2, 75, 15, 82, 91, 63], ⟨47, true, (38639/200000)⟩⟩, ⟨.polynomial 10, [80, 29, 79, 88, 35, 87, 66], ⟨167, true, (142189/1000000)⟩⟩, ⟨.polynomial 13, [82, 60, 16, 26, 32, 45, 70], ⟨126, true, (102563/500000)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (102563/500000)⟩, ⟨167, true, (142189/1000000)⟩, ⟨47, true, (38639/200000)⟩, ⟨169, true, (82301/500000)⟩, ⟨127, true, (41591/250000)⟩, ⟨17, true, (34351/200000)⟩, ⟨578, true, (30471/250000)⟩, ⟨45, true, (109493/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨126, true, (102563/500000)⟩, ⟨167, true, (142189/1000000)⟩, ⟨47, true, (38639/200000)⟩, ⟨169, true, (82301/500000)⟩, ⟨127, true, (41591/250000)⟩, ⟨17, true, (34351/200000)⟩, ⟨578, true, (30471/250000)⟩, ⟨45, true, (109493/500000)⟩, ⟨245, true, (205617/1000000)⟩, ⟨358, true, (112517/1000000)⟩, ⟨36, true, (119257/1000000)⟩, ⟨248, true, (322159/1000000)⟩, ⟨234, true, (325229/1000000)⟩, ⟨58, true, (488051/1000000)⟩, ⟨15, true, (178787/500000)⟩, ⟨346, true, (101631/1000000)⟩, ⟨27, true, (77/625)⟩, ⟨67, true, (43401/250000)⟩, ⟨56, true, (232773/1000000)⟩, ⟨236, true, (65299/500000)⟩, ⟨13, true, (89273/250000)⟩, ⟨123, true, (10157/31250)⟩, ⟨139, true, (87501/250000)⟩, ⟨137, true, (41017/125000)⟩, ⟨259, true, (307029/1000000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 19, 23, 25, 26, 27, 33, 34, 36, 37, 38, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [53, 0, 45, 19, 50, 56, 31], ⟨256, true, (175191/1000000)⟩⟩, ⟨.polynomial 17, [0, 23, 27, 22, 25, 50, 34], ⟨269, true, (6567/31250)⟩⟩, ⟨.polynomial 52, [46, 25, 11, 45, 53, 44, 32], ⟨178, true, (40547/250000)⟩⟩, ⟨.polynomial 53, [65, 42, 17, 49, 23, 43, 36], ⟨79, true, (132029/1000000)⟩⟩, ⟨.polynomial 20, [14, 29, 19], ⟨34, true, (333259/1000000)⟩⟩, ⟨.polynomial 54, [15, 22, 53], ⟨37, true, (385861/1000000)⟩⟩, ⟨.polynomial 22, [67, 11, 48], ⟨15, true, (71551/200000)⟩⟩, ⟨.polynomial 55, [68, 3, 47], ⟨59, true, (318029/1000000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (318029/1000000)⟩, ⟨15, true, (71551/200000)⟩, ⟨37, true, (385861/1000000)⟩, ⟨34, true, (333259/1000000)⟩, ⟨79, true, (132029/1000000)⟩, ⟨178, true, (40547/250000)⟩, ⟨269, true, (6567/31250)⟩, ⟨256, true, (175191/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 24, [27, 7, 35], ⟨235, true, (223819/500000)⟩⟩, ⟨.polynomial 56, [64, 13, 51], ⟨125, true, (88091/250000)⟩⟩, ⟨.polynomial 28, [59, 58, 11], ⟨137, true, (328189/1000000)⟩⟩, ⟨.polynomial 29, [60, 58, 14], ⟨139, true, (175301/500000)⟩⟩, ⟨.polynomial 57, [54, 18, 9], ⟨158, true, (23567/62500)⟩⟩, ⟨.polynomial 31, [25], ⟨123, true, (325229/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (71551/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [44, 63, 32, 25, 28, 24, 21], ⟨568, true, (162403/1000000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (162403/1000000)⟩, ⟨13, true, (71551/200000)⟩, ⟨123, true, (325229/1000000)⟩, ⟨158, true, (23567/62500)⟩, ⟨139, true, (175301/500000)⟩, ⟨137, true, (328189/1000000)⟩, ⟨125, true, (88091/250000)⟩, ⟨235, true, (223819/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 58, 21, 77, 81, 24, 73], ⟨247, true, (215343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 59, 22, 78, 45, 16, 17], ⟨267, true, (27083/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 60, 23, 79, 13, 71, 70], ⟨347, true, (6159/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [56, 61, 24, 80, 4, 52], ⟨137, false, (579067/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [57, 62, 25, 81, 33, 7], ⟨578, true, (24381/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 5, 80, 39, 87, 12, 79], ⟨236, true, (32657/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 37, 78, 0, 86, 84, 29], ⟨56, true, (232803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 38, 79, 1, 39, 17, 25], ⟨67, true, (34813/200000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (34813/200000)⟩, ⟨56, true, (232803/1000000)⟩, ⟨236, true, (32657/250000)⟩, ⟨578, true, (24381/200000)⟩, ⟨137, false, (579067/1000000)⟩, ⟨347, true, (6159/31250)⟩, ⟨267, true, (27083/200000)⟩, ⟨247, true, (215343/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [58, 51, 23, 2, 35, 75, 68], ⟨468, true, (136169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [58, 67, 14, 57, 91, 89, 88], ⟨27, true, (24641/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [59, 68, 15, 58, 11, 19], ⟨17, true, (34383/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [60, 69, 16, 59, 13, 17], ⟨127, true, (33289/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 29, 76, 77, 13, 22], ⟨36, true, (119427/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 30, 77, 78, 81, 10], ⟨346, true, (101667/1000000)⟩⟩, ⟨.polynomial 58, [1, 6, 78], ⟨37, true, (96623/250000)⟩⟩, ⟨.polynomial 36, [92, 4, 73], ⟨15, true, (71583/200000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (71583/200000)⟩, ⟨37, true, (96623/250000)⟩, ⟨346, true, (101667/1000000)⟩, ⟨36, true, (119427/1000000)⟩, ⟨127, true, (33289/200000)⟩, ⟨17, true, (34383/200000)⟩, ⟨27, true, (24641/200000)⟩, ⟨468, true, (136169/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨15, true, (71583/200000)⟩, ⟨37, true, (96623/250000)⟩, ⟨346, true, (101667/1000000)⟩, ⟨127, true, (33289/200000)⟩, ⟨27, true, (24641/200000)⟩, ⟨468, true, (136169/1000000)⟩, ⟨67, true, (34813/200000)⟩, ⟨56, true, (232803/1000000)⟩, ⟨236, true, (32657/250000)⟩, ⟨578, true, (24381/200000)⟩, ⟨137, false, (579067/1000000)⟩, ⟨267, true, (27083/200000)⟩, ⟨247, true, (215343/1000000)⟩, ⟨568, true, (162403/1000000)⟩, ⟨13, true, (71551/200000)⟩, ⟨123, true, (325229/1000000)⟩, ⟨139, true, (175301/500000)⟩, ⟨137, true, (328189/1000000)⟩, ⟨59, true, (318029/1000000)⟩, ⟨178, true, (40547/250000)⟩, ⟨269, true, (6567/31250)⟩, ⟨256, true, (175191/1000000)⟩, ⟨358, true, (112517/1000000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 24, 29, 30, 31, 41, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [7, 57, 13], ⟨58, true, (244103/500000)⟩⟩, ⟨.polynomial 38, [9, 55, 3], ⟨234, true, (65059/200000)⟩⟩, ⟨.polynomial 59, [10, 13, 48], ⟨237, true, (359043/1000000)⟩⟩, ⟨.polynomial 60, [11, 23, 48], ⟨239, true, (108443/250000)⟩⟩, ⟨.polynomial 39, [58, 56, 9], ⟨248, true, (322169/1000000)⟩⟩, ⟨.polynomial 61, [58, 8, 45], ⟨125, true, (70489/200000)⟩⟩, ⟨.polynomial 63, [46, 15, 25], ⟨158, true, (377093/1000000)⟩⟩, ⟨.polynomial 64, [21, 53, 8, 54, 17], ⟨36, true, (14941/125000)⟩⟩]
def state39 : List Endpoint := [⟨36, true, (14941/125000)⟩, ⟨158, true, (377093/1000000)⟩, ⟨125, true, (70489/200000)⟩, ⟨248, true, (322169/1000000)⟩, ⟨239, true, (108443/250000)⟩, ⟨237, true, (359043/1000000)⟩, ⟨234, true, (65059/200000)⟩, ⟨58, true, (244103/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 43, [23, 30, 64, 56, 40], ⟨138, true, (16789/125000)⟩⟩, ⟨.polynomial 44, [60, 0, 58, 57, 38], ⟨358, true, (28131/250000)⟩⟩, ⟨.polynomial 45, [8, 53, 65, 61, 39], ⟨245, true, (102821/500000)⟩⟩, ⟨.polynomial 4, [71, 54, 11, 62, 42], ⟨45, true, (109517/500000)⟩⟩, ⟨.polynomial 46, [71, 5, 11, 52, 47], ⟨578, true, (12193/100000)⟩⟩, ⟨.polynomial 47, [27, 53, 13, 30, 44], ⟨17, true, (85987/500000)⟩⟩, ⟨.polynomial 48, [29, 54, 8, 31, 45], ⟨127, true, (6659/40000)⟩⟩, ⟨.polynomial 65, [62, 33, 60, 15, 31, 22, 51], ⟨169, true, (164843/1000000)⟩⟩]
def state40 : List Endpoint := [⟨169, true, (164843/1000000)⟩, ⟨127, true, (6659/40000)⟩, ⟨17, true, (85987/500000)⟩, ⟨578, true, (12193/100000)⟩, ⟨45, true, (109517/500000)⟩, ⟨245, true, (102821/500000)⟩, ⟨358, true, (28131/250000)⟩, ⟨138, true, (16789/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [67, 2, 59, 17, 66, 75, 47], ⟨47, true, (96757/500000)⟩⟩, ⟨.polynomial 10, [64, 29, 63, 72, 34, 71, 50], ⟨167, true, (28441/200000)⟩⟩, ⟨.polynomial 13, [66, 44, 18, 26, 32, 39, 54], ⟨126, true, (51349/250000)⟩⟩, ⟨.polynomial 14, [70, 0, 62, 27, 67, 73, 48], ⟨256, true, (175249/1000000)⟩⟩, ⟨.polynomial 19, [17, 59, 64, 14, 16, 60, 51], ⟨279, true, (121517/1000000)⟩⟩, ⟨.polynomial 52, [63, 38, 11, 62, 70, 61, 49], ⟨178, true, (81103/500000)⟩⟩, ⟨.polynomial 53, [82, 59, 22, 66, 36, 60, 53], ⟨79, true, (16517/125000)⟩⟩, ⟨.polynomial 20, [15, 46, 25], ⟨34, true, (166783/500000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (166783/500000)⟩, ⟨79, true, (16517/125000)⟩, ⟨178, true, (81103/500000)⟩, ⟨279, true, (121517/1000000)⟩, ⟨256, true, (175249/1000000)⟩, ⟨126, true, (51349/250000)⟩, ⟨167, true, (28441/200000)⟩, ⟨47, true, (96757/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [16, 30, 70], ⟨37, true, (386593/1000000)⟩⟩, ⟨.polynomial 22, [84, 11, 65], ⟨15, true, (178987/500000)⟩⟩, ⟨.polynomial 55, [85, 3, 64], ⟨59, true, (39767/125000)⟩⟩, ⟨.polynomial 24, [35, 7, 52], ⟨235, true, (223863/500000)⟩⟩, ⟨.polynomial 56, [81, 13, 68], ⟨125, true, (14099/40000)⟩⟩, ⟨.polynomial 26, [82, 8, 67], ⟨259, true, (307517/1000000)⟩⟩, ⟨.polynomial 28, [77, 76, 12], ⟨137, true, (65641/200000)⟩⟩, ⟨.polynomial 29, [78, 76, 15], ⟨139, true, (350843/1000000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (350843/1000000)⟩, ⟨137, true, (65641/200000)⟩, ⟨259, true, (307517/1000000)⟩, ⟨125, true, (14099/40000)⟩, ⟨235, true, (223863/500000)⟩, ⟨59, true, (39767/125000)⟩, ⟨15, true, (178987/500000)⟩, ⟨37, true, (386593/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [72, 19, 10], ⟨158, true, (23571/62500)⟩⟩, ⟨.polynomial 31, [31], ⟨123, true, (65059/200000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (178987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [62, 81, 41, 27, 34, 25, 22], ⟨568, true, (162439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 76, 22, 95, 99, 25, 91], ⟨247, true, (53841/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 77, 23, 96, 13, 88, 87], ⟨347, true, (49283/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [73, 78, 24, 97, 3, 69], ⟨137, false, (144759/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [74, 79, 25, 98, 38, 6], ⟨578, true, (7621/62500)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (7621/62500)⟩, ⟨137, false, (144759/250000)⟩, ⟨347, true, (49283/250000)⟩, ⟨247, true, (53841/250000)⟩, ⟨568, true, (162439/1000000)⟩, ⟨13, true, (178987/500000)⟩, ⟨123, true, (65059/200000)⟩, ⟨158, true, (23571/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨578, true, (7621/62500)⟩, ⟨137, false, (144759/250000)⟩, ⟨347, true, (49283/250000)⟩, ⟨247, true, (53841/250000)⟩, ⟨568, true, (162439/1000000)⟩, ⟨13, true, (178987/500000)⟩, ⟨123, true, (65059/200000)⟩, ⟨139, true, (350843/1000000)⟩, ⟨137, true, (65641/200000)⟩, ⟨259, true, (307517/1000000)⟩, ⟨125, true, (14099/40000)⟩, ⟨235, true, (223863/500000)⟩, ⟨59, true, (39767/125000)⟩, ⟨15, true, (178987/500000)⟩, ⟨37, true, (386593/1000000)⟩, ⟨178, true, (81103/500000)⟩, ⟨256, true, (175249/1000000)⟩, ⟨167, true, (28441/200000)⟩, ⟨47, true, (96757/500000)⟩, ⟨45, true, (109517/500000)⟩, ⟨358, true, (28131/250000)⟩, ⟨248, true, (322169/1000000)⟩, ⟨346, true, (101667/1000000)⟩, ⟨27, true, (24641/200000)⟩, ⟨56, true, (232803/1000000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 22, 23, 28, 30, 35, 42, 44, 47, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 4, 59, 24, 66, 11, 58], ⟨236, true, (65319/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 23, 57, 0, 65, 63, 20], ⟨56, true, (232813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 24, 58, 1, 25, 16, 20], ⟨67, true, (43559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [37, 30, 19, 2, 24, 54, 47], ⟨468, true, (136171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [37, 46, 12, 36, 70, 68, 67], ⟨27, true, (61603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [38, 47, 13, 37, 10, 18], ⟨17, true, (86013/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [39, 48, 14, 38, 12, 16], ⟨127, true, (333/2000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 24, 55, 56, 12, 21], ⟨36, true, (59793/500000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (59793/500000)⟩, ⟨127, true, (333/2000)⟩, ⟨17, true, (86013/500000)⟩, ⟨27, true, (61603/500000)⟩, ⟨468, true, (136171/1000000)⟩, ⟨67, true, (43559/250000)⟩, ⟨56, true, (232813/1000000)⟩, ⟨236, true, (65319/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 25, 56, 57, 60, 10], ⟨346, true, (101679/1000000)⟩⟩, ⟨.polynomial 58, [1, 6, 57], ⟨37, true, (193411/500000)⟩⟩, ⟨.polynomial 66, [35, 69, 6], ⟨48, true, (170771/500000)⟩⟩, ⟨.polynomial 36, [72, 5, 53], ⟨15, true, (179013/500000)⟩⟩, ⟨.polynomial 37, [10, 71, 16], ⟨58, true, (122063/250000)⟩⟩, ⟨.polynomial 38, [12, 69, 4], ⟨234, true, (325317/1000000)⟩⟩, ⟨.polynomial 39, [70, 68, 10], ⟨248, true, (322171/1000000)⟩⟩, ⟨.polynomial 61, [70, 8, 57], ⟨125, true, (141/400)⟩⟩]
def state45 : List Endpoint := [⟨125, true, (141/400)⟩, ⟨248, true, (322171/1000000)⟩, ⟨234, true, (325317/1000000)⟩, ⟨58, true, (122063/250000)⟩, ⟨15, true, (179013/500000)⟩, ⟨48, true, (170771/500000)⟩, ⟨37, true, (193411/500000)⟩, ⟨346, true, (101679/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [58, 16, 31], ⟨158, true, (188571/500000)⟩⟩, ⟨.polynomial 64, [22, 65, 7, 66, 18], ⟨36, true, (119623/1000000)⟩⟩, ⟨.polynomial 43, [24, 38, 76, 68, 52], ⟨138, true, (5373/40000)⟩⟩, ⟨.polynomial 44, [72, 0, 70, 69, 50], ⟨358, true, (56263/500000)⟩⟩, ⟨.polynomial 45, [6, 65, 77, 73, 51], ⟨245, true, (205651/1000000)⟩⟩, ⟨.polynomial 4, [83, 66, 9, 74, 54], ⟨45, true, (4381/20000)⟩⟩, ⟨.polynomial 46, [83, 5, 9, 64, 59], ⟨578, true, (121943/1000000)⟩⟩, ⟨.polynomial 47, [28, 65, 11, 31, 56], ⟨17, true, (86023/500000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (86023/500000)⟩, ⟨578, true, (121943/1000000)⟩, ⟨45, true, (4381/20000)⟩, ⟨245, true, (205651/1000000)⟩, ⟨358, true, (56263/500000)⟩, ⟨138, true, (5373/40000)⟩, ⟨36, true, (119623/1000000)⟩, ⟨158, true, (188571/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [30, 66, 8, 32, 57], ⟨127, true, (166509/1000000)⟩⟩, ⟨.polynomial 65, [74, 37, 72, 13, 32, 23, 63], ⟨169, true, (82467/500000)⟩⟩, ⟨.polynomial 49, [79, 2, 71, 16, 78, 87, 59], ⟨47, true, (193629/1000000)⟩⟩, ⟨.polynomial 10, [76, 30, 75, 84, 35, 83, 62], ⟨167, true, (142211/1000000)⟩⟩, ⟨.polynomial 13, [78, 56, 16, 27, 33, 44, 66], ⟨126, true, (51371/250000)⟩⟩, ⟨.polynomial 14, [82, 0, 74, 28, 79, 85, 60], ⟨256, true, (43817/250000)⟩⟩, ⟨.polynomial 17, [0, 37, 56, 36, 39, 79, 63], ⟨269, true, (52621/250000)⟩⟩, ⟨.polynomial 52, [75, 39, 11, 74, 82, 73, 61], ⟨178, true, (40553/250000)⟩⟩]
def state47 : List Endpoint := [⟨178, true, (40553/250000)⟩, ⟨269, true, (52621/250000)⟩, ⟨256, true, (43817/250000)⟩, ⟨126, true, (51371/250000)⟩, ⟨167, true, (142211/1000000)⟩, ⟨47, true, (193629/1000000)⟩, ⟨169, true, (82467/500000)⟩, ⟨127, true, (166509/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨178, true, (40553/250000)⟩, ⟨269, true, (52621/250000)⟩, ⟨256, true, (43817/250000)⟩, ⟨126, true, (51371/250000)⟩, ⟨167, true, (142211/1000000)⟩, ⟨47, true, (193629/1000000)⟩, ⟨169, true, (82467/500000)⟩, ⟨127, true, (166509/1000000)⟩, ⟨17, true, (86023/500000)⟩, ⟨578, true, (121943/1000000)⟩, ⟨45, true, (4381/20000)⟩, ⟨245, true, (205651/1000000)⟩, ⟨358, true, (56263/500000)⟩, ⟨36, true, (119623/1000000)⟩, ⟨248, true, (322171/1000000)⟩, ⟨234, true, (325317/1000000)⟩, ⟨58, true, (122063/250000)⟩, ⟨15, true, (179013/500000)⟩, ⟨48, true, (170771/500000)⟩, ⟨346, true, (101679/1000000)⟩, ⟨27, true, (61603/500000)⟩, ⟨67, true, (43559/250000)⟩, ⟨56, true, (232813/1000000)⟩, ⟨236, true, (65319/500000)⟩, ⟨13, true, (178987/500000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 23, 27, 29, 30, 31, 37, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 53, [60, 39, 17, 45, 24, 40, 33], ⟨79, true, (132171/1000000)⟩⟩, ⟨.polynomial 20, [14, 26, 20], ⟨34, true, (333673/1000000)⟩⟩, ⟨.polynomial 54, [15, 23, 49], ⟨37, true, (386859/1000000)⟩⟩, ⟨.polynomial 22, [62, 11, 45], ⟨15, true, (179023/500000)⟩⟩, ⟨.polynomial 55, [63, 3, 44], ⟨59, true, (318171/1000000)⟩⟩, ⟨.polynomial 24, [28, 7, 32], ⟨235, true, (89551/200000)⟩⟩, ⟨.polynomial 56, [59, 13, 48], ⟨125, true, (352509/1000000)⟩⟩, ⟨.polynomial 28, [55, 54, 11], ⟨137, true, (328211/1000000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (328211/1000000)⟩, ⟨125, true, (352509/1000000)⟩, ⟨235, true, (89551/200000)⟩, ⟨59, true, (318171/1000000)⟩, ⟨15, true, (179023/500000)⟩, ⟨37, true, (386859/1000000)⟩, ⟨34, true, (333673/1000000)⟩, ⟨79, true, (132171/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [56, 54, 14], ⟨139, true, (175467/500000)⟩⟩, ⟨.polynomial 57, [51, 18, 9], ⟨158, true, (75431/200000)⟩⟩, ⟨.polynomial 31, [25], ⟨123, true, (325317/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (179023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [41, 59, 33, 25, 28, 24, 21], ⟨568, true, (162449/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 55, 21, 72, 76, 24, 68], ⟨247, true, (215371/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 56, 22, 73, 42, 16, 17], ⟨267, true, (67759/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [52, 57, 23, 74, 13, 67, 66], ⟨347, true, (197147/1000000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (197147/1000000)⟩, ⟨267, true, (67759/500000)⟩, ⟨247, true, (215371/1000000)⟩, ⟨568, true, (162449/1000000)⟩, ⟨13, true, (179023/500000)⟩, ⟨123, true, (325317/1000000)⟩, ⟨158, true, (75431/200000)⟩, ⟨139, true, (175467/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [53, 58, 24, 75, 4, 49], ⟨137, false, (289513/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [54, 59, 25, 76, 33, 7], ⟨578, true, (24389/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 5, 75, 40, 82, 12, 74], ⟨236, true, (130641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 38, 73, 0, 81, 79, 29], ⟨56, true, (232817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 39, 74, 1, 40, 17, 25], ⟨67, true, (174297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [54, 63, 13, 53, 9, 17], ⟨17, true, (172063/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [55, 64, 14, 54, 11, 15], ⟨127, true, (166517/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [6, 27, 70, 71, 11, 20], ⟨36, true, (59821/500000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (59821/500000)⟩, ⟨127, true, (166517/1000000)⟩, ⟨17, true, (172063/1000000)⟩, ⟨67, true, (174297/1000000)⟩, ⟨56, true, (232817/1000000)⟩, ⟨236, true, (130641/1000000)⟩, ⟨578, true, (24389/200000)⟩, ⟨137, false, (289513/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 28, 71, 72, 75, 8], ⟨346, true, (101683/1000000)⟩⟩, ⟨.polynomial 58, [1, 4, 72], ⟨37, true, (386939/1000000)⟩⟩, ⟨.polynomial 36, [85, 4, 68], ⟨15, true, (358063/1000000)⟩⟩, ⟨.polynomial 37, [7, 84, 14], ⟨58, true, (244133/500000)⟩⟩, ⟨.polynomial 38, [9, 82, 3], ⟨234, true, (81331/250000)⟩⟩, ⟨.polynomial 59, [10, 14, 76], ⟨237, true, (359159/1000000)⟩⟩, ⟨.polynomial 60, [11, 31, 76], ⟨239, true, (3473/8000)⟩⟩, ⟨.polynomial 61, [84, 8, 73], ⟨125, true, (352517/1000000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (352517/1000000)⟩, ⟨239, true, (3473/8000)⟩, ⟨237, true, (359159/1000000)⟩, ⟨234, true, (81331/250000)⟩, ⟨58, true, (244133/500000)⟩, ⟨15, true, (358063/1000000)⟩, ⟨37, true, (386939/1000000)⟩, ⟨346, true, (101683/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨125, true, (352517/1000000)⟩, ⟨239, true, (3473/8000)⟩, ⟨237, true, (359159/1000000)⟩, ⟨234, true, (81331/250000)⟩, ⟨58, true, (244133/500000)⟩, ⟨15, true, (358063/1000000)⟩, ⟨37, true, (386939/1000000)⟩, ⟨346, true, (101683/1000000)⟩, ⟨67, true, (174297/1000000)⟩, ⟨56, true, (232817/1000000)⟩, ⟨236, true, (130641/1000000)⟩, ⟨578, true, (24389/200000)⟩, ⟨137, false, (289513/500000)⟩, ⟨247, true, (215371/1000000)⟩, ⟨13, true, (179023/500000)⟩, ⟨123, true, (325317/1000000)⟩, ⟨139, true, (175467/500000)⟩, ⟨137, true, (328211/1000000)⟩, ⟨59, true, (318171/1000000)⟩, ⟨178, true, (40553/250000)⟩, ⟨256, true, (43817/250000)⟩, ⟨358, true, (56263/500000)⟩, ⟨248, true, (322171/1000000)⟩, ⟨48, true, (170771/500000)⟩, ⟨46, true, (112371/1000000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 18, 20, 21, 23, 24, 27, 32, 34, 44, 46, 50, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [41, 11, 19], ⟨158, true, (377157/1000000)⟩⟩, ⟨.polynomial 64, [15, 47, 7, 48, 13], ⟨36, true, (23931/200000)⟩⟩, ⟨.polynomial 43, [17, 23, 57, 50, 35], ⟨138, true, (134329/1000000)⟩⟩, ⟨.polynomial 44, [54, 0, 52, 51, 33], ⟨358, true, (112527/1000000)⟩⟩, ⟨.polynomial 45, [7, 47, 58, 55, 34], ⟨245, true, (102827/500000)⟩⟩, ⟨.polynomial 46, [63, 4, 9, 46, 41], ⟨578, true, (121947/1000000)⟩⟩, ⟨.polynomial 47, [20, 47, 11, 23, 38], ⟨17, true, (17207/100000)⟩⟩, ⟨.polynomial 48, [22, 48, 7, 24, 39], ⟨127, true, (4163/25000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (4163/25000)⟩, ⟨17, true, (17207/100000)⟩, ⟨578, true, (121947/1000000)⟩, ⟨245, true, (102827/500000)⟩, ⟨358, true, (112527/1000000)⟩, ⟨138, true, (134329/1000000)⟩, ⟨36, true, (23931/200000)⟩, ⟨158, true, (377157/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 65, [55, 26, 53, 13, 24, 17, 45], ⟨169, true, (164967/1000000)⟩⟩, ⟨.polynomial 10, [56, 22, 55, 63, 26, 62, 43], ⟨167, true, (35553/250000)⟩⟩, ⟨.polynomial 13, [58, 37, 15, 20, 24, 30, 47], ⟨126, true, (205513/1000000)⟩⟩, ⟨.polynomial 14, [62, 0, 54, 21, 59, 64, 41], ⟨256, true, (87637/500000)⟩⟩, ⟨.polynomial 19, [14, 52, 56, 12, 13, 53, 44], ⟨279, true, (60787/500000)⟩⟩, ⟨.polynomial 20, [11, 37, 20], ⟨34, true, (333709/1000000)⟩⟩, ⟨.polynomial 22, [72, 7, 55], ⟨15, true, (35807/100000)⟩⟩, ⟨.polynomial 24, [25, 3, 41], ⟨235, true, (111941/250000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (111941/250000)⟩, ⟨15, true, (35807/100000)⟩, ⟨34, true, (333709/1000000)⟩, ⟨279, true, (60787/500000)⟩, ⟨256, true, (87637/500000)⟩, ⟨126, true, (205513/1000000)⟩, ⟨167, true, (35553/250000)⟩, ⟨169, true, (164967/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [68, 8, 57], ⟨125, true, (8813/25000)⟩⟩, ⟨.polynomial 26, [69, 4, 56], ⟨259, true, (153787/500000)⟩⟩, ⟨.polynomial 28, [65, 64, 8], ⟨137, true, (82053/250000)⟩⟩, ⟨.polynomial 29, [66, 64, 10], ⟨139, true, (350967/1000000)⟩⟩, ⟨.polynomial 31, [23], ⟨123, true, (81331/250000)⟩⟩, ⟨.polynomial 32, [6], ⟨13, true, (35807/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [50, 68, 30, 20, 26, 18, 16], ⟨568, true, (162453/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 64, 16, 81, 84, 18, 77], ⟨247, true, (107687/500000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (107687/500000)⟩, ⟨568, true, (162453/1000000)⟩, ⟨13, true, (35807/100000)⟩, ⟨123, true, (81331/250000)⟩, ⟨139, true, (350967/1000000)⟩, ⟨137, true, (82053/250000)⟩, ⟨259, true, (153787/500000)⟩, ⟨125, true, (8813/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨247, true, (107687/500000)⟩, ⟨568, true, (162453/1000000)⟩, ⟨13, true, (35807/100000)⟩, ⟨123, true, (81331/250000)⟩, ⟨139, true, (350967/1000000)⟩, ⟨137, true, (82053/250000)⟩, ⟨259, true, (153787/500000)⟩, ⟨125, true, (8813/25000)⟩, ⟨235, true, (111941/250000)⟩, ⟨15, true, (35807/100000)⟩, ⟨34, true, (333709/1000000)⟩, ⟨256, true, (87637/500000)⟩, ⟨167, true, (35553/250000)⟩, ⟨17, true, (17207/100000)⟩, ⟨56, true, (232817/1000000)⟩, ⟨248, true, (322171/1000000)⟩, ⟨48, true, (170771/500000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨26, true, (3179/31250)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 33, 46, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [27, 32, 13, 49, 10, 42, 41], ⟨347, true, (6161/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [28, 33, 14, 50, 3, 24], ⟨137, false, (579023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [28, 3, 49, 16, 54, 10, 48], ⟨236, true, (65321/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [26, 35, 8, 25, 5, 12], ⟨17, true, (6883/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [27, 36, 9, 26, 7, 11], ⟨127, true, (166523/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 17, 42, 43, 46, 4], ⟨346, true, (20337/200000)⟩⟩, ⟨.polynomial 36, [55, 2, 38], ⟨15, true, (14323/40000)⟩⟩, ⟨.polynomial 38, [4, 51, 1], ⟨234, true, (325327/1000000)⟩⟩]
def state55 : List Endpoint := [⟨234, true, (325327/1000000)⟩, ⟨15, true, (14323/40000)⟩, ⟨346, true, (20337/200000)⟩, ⟨127, true, (166523/1000000)⟩, ⟨17, true, (6883/40000)⟩, ⟨236, true, (65321/500000)⟩, ⟨137, false, (579023/1000000)⟩, ⟨347, true, (6161/31250)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 61, [51, 3, 40], ⟨125, true, (352523/1000000)⟩⟩, ⟨.polynomial 47, [11, 41, 2, 14, 32], ⟨17, true, (172077/1000000)⟩⟩, ⟨.polynomial 48, [13, 42, 1, 15, 33], ⟨127, true, (41631/250000)⟩⟩, ⟨.polynomial 10, [49, 11, 48, 56, 16, 55, 36], ⟨167, true, (142213/1000000)⟩⟩, ⟨.polynomial 13, [51, 31, 5, 9, 14, 23, 40], ⟨126, true, (102761/500000)⟩⟩, ⟨.polynomial 14, [55, 0, 47, 10, 52, 57, 34], ⟨256, true, (43819/250000)⟩⟩, ⟨.polynomial 17, [0, 18, 31, 17, 20, 52, 37], ⟨269, true, (6579/31250)⟩⟩, ⟨.polynomial 53, [65, 44, 8, 50, 17, 45, 38], ⟨79, true, (66093/500000)⟩⟩]
def state56 : List Endpoint := [⟨79, true, (66093/500000)⟩, ⟨269, true, (6579/31250)⟩, ⟨256, true, (43819/250000)⟩, ⟨126, true, (102761/500000)⟩, ⟨167, true, (142213/1000000)⟩, ⟨127, true, (41631/250000)⟩, ⟨17, true, (172077/1000000)⟩, ⟨125, true, (352523/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [65, 6, 48], ⟨15, true, (358077/1000000)⟩⟩, ⟨.polynomial 55, [66, 1, 47], ⟨59, true, (159093/500000)⟩⟩, ⟨.polynomial 24, [15, 4, 36], ⟨235, true, (447767/1000000)⟩⟩, ⟨.polynomial 56, [62, 8, 51], ⟨125, true, (88131/250000)⟩⟩, ⟨.polynomial 28, [58, 57, 8], ⟨137, true, (328213/1000000)⟩⟩, ⟨.polynomial 32, [4], ⟨13, true, (358077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 54, 12, 71, 41, 8, 9], ⟨267, true, (135529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 17, 67, 20, 3, 62, 57], ⟨156, true, (174403/500000)⟩⟩]
def state57 : List Endpoint := [⟨156, true, (174403/500000)⟩, ⟨267, true, (135529/1000000)⟩, ⟨13, true, (358077/1000000)⟩, ⟨137, true, (328213/1000000)⟩, ⟨125, true, (88131/250000)⟩, ⟨235, true, (447767/1000000)⟩, ⟨59, true, (159093/500000)⟩, ⟨15, true, (358077/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨156, true, (174403/500000)⟩, ⟨267, true, (135529/1000000)⟩, ⟨13, true, (358077/1000000)⟩, ⟨137, true, (328213/1000000)⟩, ⟨235, true, (447767/1000000)⟩, ⟨59, true, (159093/500000)⟩, ⟨15, true, (358077/1000000)⟩, ⟨269, true, (6579/31250)⟩, ⟨256, true, (43819/250000)⟩, ⟨234, true, (325327/1000000)⟩, ⟨236, true, (65321/500000)⟩, ⟨248, true, (322171/1000000)⟩, ⟨48, true, (170771/500000)⟩, ⟨569, true, (18137/62500)⟩, ⟨356, true, (141849/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 5, 6, 7, 9, 10, 16, 21, 39, 40, 41, 42, 44, 45, 46, 47, 48, 54, 55, 56, 57, 60, 61, 63, 64, 68, 70, 71, 72, 73, 75, 76] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [19, 14, 8, 10, 33, 2, 6], ⟨16, true, (200693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 23, 4, 18, 3, 7], ⟨17, true, (172079/1000000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (172079/1000000)⟩, ⟨16, true, (200693/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-358077/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-170771/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-159093/500000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-325327/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-447767/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-322171/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-65321/500000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-200693/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-174403/500000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-172079/1000000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-135529/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-6579/31250),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor32 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-18137/62500),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2]),(-1,[4])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (358077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((358077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (170771/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((170771/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (159093/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((159093/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (325327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((325327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (447767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((447767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (322171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((322171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (65321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((65321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (200693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((200693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (174403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((174403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (172079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((172079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (135529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((135529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (6579/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((6579/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (18137/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((18137/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((7747/62500),(466323/1000000)), ((1932/15625),(426171/1000000)), ((114283/200000),(873907/1000000)), ((8284/15625),(430749/500000)), ((536773/1000000),(873907/1000000)), ((6671/12500),(876051/1000000)), ((113073/250000),(700543/1000000)), ((27119/125000),(461267/1000000)), ((114399/500000),(322063/500000)), ((624421/1000000),(54753/62500)), ((370501/500000),1), ((7747/62500),(247009/500000)), ((1932/15625),(503371/1000000)), ((706071/1000000),1)]

def box0 : Box := [((31/251),(467961/1000000)), ((31/251),(53591/125000)), ((71409/125000),(220/251)), ((463811/1000000),(220/251)), ((529671/1000000),(220/251)), ((532039/1000000),(220/251)), ((121033/500000),(184439/250000)), ((31/251),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((702049/1000000),1), ((31/251),(534953/1000000)), ((31/251),(513473/1000000)), ((691809/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(467961/1000000)⟩, ⟨0,5,true,(532039/1000000)⟩, ⟨1,3,true,(463811/1000000)⟩, ⟨1,11,false,(534953/1000000)⟩, ⟨2,12,false,(513473/1000000)⟩, ⟨3,1,false,(252663/500000)⟩, ⟨4,1,false,(53591/125000)⟩, ⟨4,2,true,(71409/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(467961/1000000)), ((31/251),(53591/125000)), ((71409/125000),(220/251)), ((491073/1000000),(215703/250000)), ((106697/200000),(220/251)), ((532039/1000000),(220/251)), ((8329/31250),(184439/250000)), ((86749/500000),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((184447/250000),1), ((31/251),(508927/1000000)), ((31/251),(513473/1000000)), ((704083/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(491073/1000000)⟩, ⟨5,11,false,(508927/1000000)⟩, ⟨6,10,true,(184447/250000)⟩, ⟨7,3,false,(215703/250000)⟩, ⟨8,4,true,(106697/200000)⟩, ⟨9,13,true,(704083/1000000)⟩, ⟨10,7,true,(86749/500000)⟩, ⟨11,6,true,(8329/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(467961/1000000)), ((31/251),(53591/125000)), ((71409/125000),(220/251)), ((491073/1000000),(215703/250000)), ((106697/200000),(220/251)), ((532039/1000000),(220/251)), ((451231/1000000),(36247/50000)), ((43301/200000),(116499/200000)), ((14283/62500),(161721/250000)), ((299269/500000),(220/251)), ((184447/250000),1), ((31/251),(508927/1000000)), ((31/251),(513473/1000000)), ((704083/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(116499/200000)⟩, ⟨13,8,true,(14283/62500)⟩, ⟨14,6,true,(7473/25000)⟩, ⟨15,6,false,(36247/50000)⟩, ⟨16,6,true,(334033/1000000)⟩, ⟨17,9,true,(299269/500000)⟩, ⟨18,7,true,(43301/200000)⟩, ⟨19,6,true,(451231/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(467961/1000000)), ((123569/1000000),(53591/125000)), ((71409/125000),(874207/1000000)), ((530031/1000000),(215703/250000)), ((106697/200000),(874207/1000000)), ((532039/1000000),(219029/250000)), ((451231/1000000),(704899/1000000)), ((43301/200000),(242971/500000)), ((14283/62500),(161721/250000)), ((299269/500000),(220/251)), ((184447/250000),1), ((31/251),(508927/1000000)), ((123569/1000000),(513473/1000000)), ((704083/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,false,(242971/500000)⟩, ⟨20,6,false,(704899/1000000)⟩, ⟨21,2,false,(874207/1000000)⟩, ⟨22,4,false,(874207/1000000)⟩, ⟨23,5,false,(219029/250000)⟩, ⟨24,12,true,(123569/1000000)⟩, ⟨25,1,true,(123569/1000000)⟩, ⟨26,3,true,(530031/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61947/500000),(233257/500000)), ((123633/1000000),(10661/25000)), ((71409/125000),(874207/1000000)), ((530031/1000000),(215703/250000)), ((106697/200000),(874207/1000000)), ((66687/125000),(219029/250000)), ((451231/1000000),(704899/1000000)), ((43301/200000),(242971/500000)), ((14283/62500),(161721/250000)), ((299269/500000),(220/251)), ((184447/250000),1), ((24781/200000),(508927/1000000)), ((123633/1000000),(20441/40000)), ((704083/1000000),1)]
def cutGroup4 : List Cut := [⟨27,0,true,(61947/500000)⟩, ⟨28,1,true,(123633/1000000)⟩, ⟨0,0,false,(233257/500000)⟩, ⟨0,5,true,(66687/125000)⟩, ⟨2,12,false,(20441/40000)⟩, ⟨29,12,true,(123633/1000000)⟩, ⟨30,11,true,(24781/200000)⟩, ⟨4,1,false,(10661/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61947/500000),(233257/500000)), ((123633/1000000),(10661/25000)), ((2857/5000),(874139/1000000)), ((530031/1000000),(172329/200000)), ((536481/1000000),(874207/1000000)), ((66687/125000),(175219/200000)), ((451231/1000000),(704899/1000000)), ((43301/200000),(242971/500000)), ((14283/62500),(161721/250000)), ((299269/500000),(220/251)), ((11574/15625),1), ((24781/200000),(495191/1000000)), ((123633/1000000),(20441/40000)), ((704083/1000000),1)]
def cutGroup5 : List Cut := [⟨4,2,true,(2857/5000)⟩, ⟨5,11,false,(495191/1000000)⟩, ⟨6,2,false,(874139/1000000)⟩, ⟨6,10,true,(11574/15625)⟩, ⟨31,4,true,(534273/1000000)⟩, ⟨7,3,false,(172329/200000)⟩, ⟨8,4,true,(536481/1000000)⟩, ⟨9,5,false,(175219/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61947/500000),(233257/500000)), ((123633/1000000),(10661/25000)), ((2857/5000),(874139/1000000)), ((530031/1000000),(172329/200000)), ((536481/1000000),(874207/1000000)), ((66687/125000),(175219/200000)), ((452169/1000000),(704899/1000000)), ((108449/500000),(242971/500000)), ((228767/1000000),(32221/50000)), ((312127/500000),(175219/200000)), ((11574/15625),1), ((24781/200000),(495191/1000000)), ((123633/1000000),(251913/500000)), ((176463/250000),1)]
def cutGroup6 : List Cut := [⟨9,13,true,(176463/250000)⟩, ⟨32,12,false,(251913/500000)⟩, ⟨33,9,false,(175219/200000)⟩, ⟨13,8,true,(228767/1000000)⟩, ⟨17,9,true,(312127/500000)⟩, ⟨34,8,false,(32221/50000)⟩, ⟨18,7,true,(108449/500000)⟩, ⟨19,6,true,(452169/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((30979/250000),(233257/500000)), ((123633/1000000),(10661/25000)), ((2857/5000),(436969/500000)), ((530031/1000000),(172329/200000)), ((536481/1000000),(436969/500000)), ((66687/125000),(876051/1000000)), ((452169/1000000),(700819/1000000)), ((108449/500000),(232691/500000)), ((228767/1000000),(32221/50000)), ((312127/500000),(175219/200000)), ((11574/15625),1), ((30979/250000),(495191/1000000)), ((123633/1000000),(251913/500000)), ((176463/250000),1)]
def cutGroup7 : List Cut := [⟨19,7,false,(232691/500000)⟩, ⟨20,6,false,(700819/1000000)⟩, ⟨35,4,false,(874139/1000000)⟩, ⟨36,0,true,(30979/250000)⟩, ⟨37,11,true,(30979/250000)⟩, ⟨21,2,false,(436969/500000)⟩, ⟨22,4,false,(436969/500000)⟩, ⟨23,5,false,(876051/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7747/62500),(466323/1000000)), ((1932/15625),(426171/1000000)), ((2857/5000),(436969/500000)), ((8284/15625),(172329/200000)), ((536481/1000000),(436969/500000)), ((6671/12500),(876051/1000000)), ((452169/1000000),(700819/1000000)), ((108449/500000),(232691/500000)), ((228767/1000000),(32221/50000)), ((312127/500000),(175219/200000)), ((11574/15625),1), ((7747/62500),(495191/1000000)), ((1932/15625),(251913/500000)), ((176463/250000),1)]
def cutGroup8 : List Cut := [⟨24,12,true,(1932/15625)⟩, ⟨25,1,true,(1932/15625)⟩, ⟨26,3,true,(8284/15625)⟩, ⟨27,0,true,(7747/62500)⟩, ⟨0,0,false,(466323/1000000)⟩, ⟨0,5,true,(6671/12500)⟩, ⟨30,11,true,(7747/62500)⟩, ⟨4,1,false,(426171/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((7747/62500),(466323/1000000)), ((1932/15625),(426171/1000000)), ((114283/200000),(436969/500000)), ((8284/15625),(430749/500000)), ((536773/1000000),(436969/500000)), ((6671/12500),(876051/1000000)), ((452169/1000000),(700819/1000000)), ((108449/500000),(232691/500000)), ((228767/1000000),(32221/50000)), ((312127/500000),(54753/62500)), ((370501/500000),1), ((7747/62500),(247009/500000)), ((1932/15625),(503371/1000000)), ((706071/1000000),1)]
def cutGroup9 : List Cut := [⟨4,2,true,(114283/200000)⟩, ⟨5,11,false,(247009/500000)⟩, ⟨6,10,true,(370501/500000)⟩, ⟨7,3,false,(430749/500000)⟩, ⟨8,4,true,(536773/1000000)⟩, ⟨9,13,true,(706071/1000000)⟩, ⟨32,12,false,(503371/1000000)⟩, ⟨33,9,false,(54753/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((7747/62500),(466323/1000000)), ((1932/15625),(426171/1000000)), ((114283/200000),(873907/1000000)), ((8284/15625),(430749/500000)), ((536773/1000000),(436969/500000)), ((6671/12500),(876051/1000000)), ((113073/250000),(700543/1000000)), ((27119/125000),(461267/1000000)), ((114399/500000),(322063/500000)), ((624421/1000000),(54753/62500)), ((370501/500000),1), ((7747/62500),(247009/500000)), ((1932/15625),(503371/1000000)), ((706071/1000000),1)]
def cutGroup10 : List Cut := [⟨13,8,true,(114399/500000)⟩, ⟨17,9,true,(624421/1000000)⟩, ⟨34,8,false,(322063/500000)⟩, ⟨18,7,true,(27119/125000)⟩, ⟨19,6,true,(113073/250000)⟩, ⟨19,7,false,(461267/1000000)⟩, ⟨20,6,false,(700543/1000000)⟩, ⟨21,2,false,(873907/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,4,false,(873907/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  exact coordinate_bounds p hbox hs hstate58


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((7012900181/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-24629167303/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-93493177883/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-49655932313/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-24705459037/250000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-13299863259/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1456270437/15625000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-88913394661/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10861899597/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((33445479103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2147868373/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((2112997961/3125000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨689, false, (64992216561/125000000000)⟩, ⟨569, false, (73436101179/125000000000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨139, false, (2112997961/3125000000)⟩, ⟨138, false, (131550322661/200000000000)⟩, ⟨359, false, (750259/1000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨134, false, (173547039501/200000000000)⟩, ⟨245, false, (4108269/6250000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨237, false, (41078931027/62500000000)⟩, ⟨123, false, (657265147209/1000000000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨14, false, (752099/1000000)⟩, ⟨39, false, (12937161277/15625000000)⟩, ⟨13, false, (657264580793/1000000000000)⟩, ⟨35, false, (873907/1000000)⟩, ⟨34, false, (32466767949/40000000000)⟩, ⟨25, false, (79370074341/125000000000)⟩, ⟨24, false, (25389404997/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (200559488609/1000000000000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨125, true, (6882491/20000000)⟩, ⟨249, true, (145818063969/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨245, true, (11756583217/62500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93493177883/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨34, true, (4450931087/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (64992216561/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((64992216561/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (73436101179/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((73436101179/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (29336385633/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((29336385633/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (2112997961/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((2112997961/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (131550322661/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((131550322661/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (750259/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750259/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (873907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((873907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (173547039501/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((173547039501/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (4108269/6250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((4108269/6250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (750259/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((750259/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41078931027/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41078931027/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (657265147209/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((657265147209/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (750259/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((750259/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (323173313991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((323173313991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41078931027/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41078931027/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (54753/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((54753/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (657264580793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((657264580793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (752099/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((752099/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12937161277/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12937161277/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (657264580793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((657264580793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32466767949/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32466767949/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (79370074341/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((79370074341/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (25389404997/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((25389404997/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (285479904939/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-285479904939/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (200559488609/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-200559488609/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (33163614367/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-33163614367/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (126093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-126093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (6882491/20000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-6882491/20000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (145818063969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-145818063969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (33261668551/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-33261668551/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11756583217/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11756583217/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (93493177883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-93493177883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (277630319317/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-277630319317/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4450931087/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4450931087/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17485567/100000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17485567/100000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (170098423/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-170098423/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 5 6 8
def clause : Clause := [[(-1,[356, 248]), (1,[568, 234]), (-1,[368, 245]), (-1,[358, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 1 2 3 7 9
def clause : Clause := [[(-1,[237, 159]), (-1,[379, 125]), (1,[279, 135]), (-1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 63, 36], ⟨39, true, (279493/1000000)⟩⟩, ⟨.polynomial 1, [76, 68, 73, 70, 23], ⟨13, true, (12219/100000)⟩⟩, ⟨.polynomial 2, [77, 58, 74, 64, 25], ⟨123, true, (118853/1000000)⟩⟩, ⟨.polynomial 3, [51, 39, 48, 44, 6], ⟨346, true, (112247/1000000)⟩⟩, ⟨.polynomial 4, [48, 40, 46, 45, 7], ⟨356, true, (133827/1000000)⟩⟩, ⟨.polynomial 5, [67, 36, 61, 52, 12], ⟨247, true, (76453/500000)⟩⟩, ⟨.polynomial 6, [62, 38, 60, 40, 14], ⟨148, true, (48429/250000)⟩⟩, ⟨.polynomial 7, [76, 41, 74, 56, 13], ⟨45, true, (108763/500000)⟩⟩]
def state0 : List Endpoint := [⟨45, true, (108763/500000)⟩, ⟨148, true, (48429/250000)⟩, ⟨247, true, (76453/500000)⟩, ⟨356, true, (133827/1000000)⟩, ⟨346, true, (112247/1000000)⟩, ⟨123, true, (118853/1000000)⟩, ⟨13, true, (12219/100000)⟩, ⟨39, true, (279493/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 37, 74, 52, 24], ⟨357, true, (44191/250000)⟩⟩, ⟨.polynomial 9, [65, 38, 61, 40, 11], ⟨127, true, (1389/8000)⟩⟩, ⟨.polynomial 10, [79, 65, 5, 84, 78, 67, 23], ⟨56, true, (8939/62500)⟩⟩, ⟨.polynomial 11, [6, 65, 48, 68, 54, 66, 24], ⟨568, true, (49107/500000)⟩⟩, ⟨.polynomial 12, [53, 6, 50, 68, 52, 67, 25], ⟨167, true, (138719/1000000)⟩⟩, ⟨.polynomial 13, [54, 66, 49, 69, 52, 68, 26], ⟨169, true, (3967/25000)⟩⟩, ⟨.polynomial 14, [63, 85, 6, 75, 83, 69, 35], ⟨256, true, (6437/62500)⟩⟩, ⟨.polynomial 15, [59, 86, 82, 76, 13, 0, 35], ⟨126, true, (23589/200000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (23589/200000)⟩, ⟨256, true, (6437/62500)⟩, ⟨169, true, (3967/25000)⟩, ⟨167, true, (138719/1000000)⟩, ⟨568, true, (49107/500000)⟩, ⟨56, true, (8939/62500)⟩, ⟨127, true, (1389/8000)⟩, ⟨357, true, (44191/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 0, 50, 77, 60, 71, 23], ⟨256, true, (6071/50000)⟩⟩, ⟨.polynomial 17, [91, 12, 72, 86, 88, 66, 29], ⟨46, true, (14441/125000)⟩⟩, ⟨.polynomial 18, [74, 13, 2, 67, 73, 62, 30], ⟨146, true, (200777/1000000)⟩⟩, ⟨.polynomial 19, [2, 58, 46, 16, 70, 60, 25], ⟨269, true, (106399/1000000)⟩⟩, ⟨.polynomial 20, [87, 55, 49, 19, 86, 59, 25], ⟨17, true, (103813/1000000)⟩⟩, ⟨.polynomial 21, [81, 49, 56, 73, 79, 50, 27], ⟨279, true, (48001/500000)⟩⟩, ⟨.polynomial 22, [96, 51, 78, 88, 94, 55, 39], ⟨257, true, (24711/250000)⟩⟩, ⟨.polynomial 23, [92, 48, 90, 58, 21, 49, 29], ⟨79, true, (12723/125000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (12723/125000)⟩, ⟨257, true, (24711/250000)⟩, ⟨279, true, (48001/500000)⟩, ⟨17, true, (103813/1000000)⟩, ⟨269, true, (106399/1000000)⟩, ⟨146, true, (200777/1000000)⟩, ⟨46, true, (14441/125000)⟩, ⟨256, true, (6071/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 88, 54], ⟨48, true, (37691/125000)⟩⟩, ⟨.polynomial 25, [91, 4, 54], ⟨15, true, (289813/1000000)⟩⟩, ⟨.polynomial 26, [15, 90, 14], ⟨58, true, (167119/500000)⟩⟩, ⟨.polynomial 27, [93, 3, 53], ⟨59, true, (35973/125000)⟩⟩, ⟨.polynomial 28, [89, 83, 24], ⟨234, true, (298247/1000000)⟩⟩, ⟨.polynomial 29, [90, 12, 24], ⟨235, true, (348247/1000000)⟩⟩, ⟨.polynomial 30, [13, 80, 18], ⟨258, true, (156317/500000)⟩⟩, ⟨.polynomial 31, [8, 9, 57], ⟨259, true, (143923/500000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (143923/500000)⟩, ⟨258, true, (156317/500000)⟩, ⟨235, true, (348247/1000000)⟩, ⟨234, true, (298247/1000000)⟩, ⟨59, true, (35973/125000)⟩, ⟨58, true, (167119/500000)⟩, ⟨15, true, (289813/1000000)⟩, ⟨48, true, (37691/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [23, 67, 58], ⟨359, true, (90691/250000)⟩⟩, ⟨.polynomial 33, [74, 71, 20], ⟨137, true, (324719/1000000)⟩⟩, ⟨.polynomial 34, [75, 70, 20], ⟨139, true, (8617/25000)⟩⟩, ⟨.polynomial 35, [7, 36], ⟨69, true, (24503/200000)⟩⟩, ⟨.polynomial 36, [63, 36], ⟨589, true, (68599/500000)⟩⟩, ⟨.polynomial 37, [8], ⟨123, true, (298247/1000000)⟩⟩, ⟨.polynomial 38, [12], ⟨13, true, (289813/1000000)⟩⟩, ⟨.polynomial 39, [73], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (289813/1000000)⟩, ⟨123, true, (298247/1000000)⟩, ⟨589, true, (68599/500000)⟩, ⟨69, true, (24503/200000)⟩, ⟨139, true, (8617/25000)⟩, ⟨137, true, (324719/1000000)⟩, ⟨359, true, (90691/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (289813/1000000)⟩, ⟨123, true, (298247/1000000)⟩, ⟨589, true, (68599/500000)⟩, ⟨69, true, (24503/200000)⟩, ⟨139, true, (8617/25000)⟩, ⟨137, true, (324719/1000000)⟩, ⟨359, true, (90691/250000)⟩, ⟨259, true, (143923/500000)⟩, ⟨258, true, (156317/500000)⟩, ⟨235, true, (348247/1000000)⟩, ⟨58, true, (167119/500000)⟩, ⟨15, true, (289813/1000000)⟩, ⟨48, true, (37691/125000)⟩, ⟨257, true, (24711/250000)⟩, ⟨17, true, (103813/1000000)⟩, ⟨269, true, (106399/1000000)⟩, ⟨146, true, (200777/1000000)⟩, ⟨46, true, (14441/125000)⟩, ⟨256, true, (6071/50000)⟩, ⟨126, true, (23589/200000)⟩, ⟨169, true, (3967/25000)⟩, ⟨56, true, (8939/62500)⟩, ⟨127, true, (1389/8000)⟩, ⟨357, true, (44191/250000)⟩, ⟨45, true, (108763/500000)⟩, ⟨148, true, (48429/250000)⟩, ⟨356, true, (133827/1000000)⟩, ⟨346, true, (112247/1000000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨139, false, (2112997961/3125000000)⟩, ⟨138, false, (131550322661/200000000000)⟩, ⟨359, false, (750259/1000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨237, false, (41078931027/62500000000)⟩, ⟨123, false, (657265147209/1000000000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨39, false, (12937161277/15625000000)⟩, ⟨13, false, (657264580793/1000000000000)⟩, ⟨35, false, (873907/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨245, true, (11756583217/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨34, true, (4450931087/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 33, 35, 36, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 78, 81, 83, 84, 85, 86, 88, 89, 90, 94, 95, 96, 97, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [59], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [43, 56, 5, 74, 12, 59, 4], ⟨568, true, (6253/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [43, 51, 17, 74, 46, 45], ⟨37, false, (1799/2500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [44, 52, 18, 75, 82, 71, 70], ⟨247, true, (56759/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 53, 19, 76, 80, 23, 24], ⟨267, true, (50509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 54, 20, 77, 80, 68, 67], ⟨347, true, (3373/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [47, 55, 21, 78, 7, 39], ⟨137, false, (73199/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [48, 56, 22, 79, 20, 58, 33], ⟨478, true, (34189/250000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (34189/250000)⟩, ⟨137, false, (73199/125000)⟩, ⟨347, true, (3373/15625)⟩, ⟨267, true, (50509/500000)⟩, ⟨247, true, (56759/250000)⟩, ⟨37, false, (1799/2500)⟩, ⟨568, true, (6253/50000)⟩, ⟨345, false, (153/500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 6, 78, 30, 88, 18, 77], ⟨236, true, (3753/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 37, 75, 0, 87, 83, 34], ⟨56, true, (118759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 38, 76, 1, 24, 34, 62], ⟨567, true, (106067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [49, 39, 77, 2, 34, 17, 61], ⟨167, true, (70171/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [49, 39, 31, 3, 89, 13, 24], ⟨16, true, (39089/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [48, 69, 8, 4, 78, 74, 5], ⟨468, true, (127313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [48, 69, 30, 5, 23, 72, 17], ⟨568, true, (1273/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 32, 72, 43, 95, 94, 92], ⟨26, true, (103471/1000000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (103471/1000000)⟩, ⟨568, true, (1273/10000)⟩, ⟨468, true, (127313/1000000)⟩, ⟨16, true, (39089/250000)⟩, ⟨167, true, (70171/500000)⟩, ⟨567, true, (106067/1000000)⟩, ⟨56, true, (118759/500000)⟩, ⟨236, true, (3753/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [49, 65, 22, 40, 53, 52], ⟨237, false, (81451/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 64, 71, 41, 18, 29, 88], ⟨17, true, (4431/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 6, 74, 75, 80, 12], ⟨346, true, (14819/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [12, 7, 75, 76, 82, 72, 71], ⟨456, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 41, 75, 77, 79, 27], ⟨356, true, (36337/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 70, 71, 73, 100, 99, 98], ⟨27, true, (62651/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 71, 72, 74, 97, 96, 23], ⟨37, true, (71107/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 72, 73, 75, 41, 13, 10], ⟨67, true, (147787/1000000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (147787/1000000)⟩, ⟨37, true, (71107/200000)⟩, ⟨27, true, (62651/500000)⟩, ⟨356, true, (36337/250000)⟩, ⟨456, true, (13047/100000)⟩, ⟨346, true, (14819/125000)⟩, ⟨17, true, (4431/31250)⟩, ⟨237, false, (81451/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (147787/1000000)⟩, ⟨37, true, (71107/200000)⟩, ⟨27, true, (62651/500000)⟩, ⟨356, true, (36337/250000)⟩, ⟨456, true, (13047/100000)⟩, ⟨346, true, (14819/125000)⟩, ⟨17, true, (4431/31250)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨568, true, (1273/10000)⟩, ⟨468, true, (127313/1000000)⟩, ⟨167, true, (70171/500000)⟩, ⟨567, true, (106067/1000000)⟩, ⟨56, true, (118759/500000)⟩, ⟨236, true, (3753/31250)⟩, ⟨347, true, (3373/15625)⟩, ⟨247, true, (56759/250000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (289813/1000000)⟩, ⟨123, true, (298247/1000000)⟩, ⟨139, true, (8617/25000)⟩, ⟨359, true, (90691/250000)⟩, ⟨259, true, (143923/500000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨138, false, (131550322661/200000000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨34, true, (4450931087/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 23, 24, 25, 26, 29, 31, 32, 38, 48, 53, 55, 57, 58, 61, 62, 63, 64, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [50, 28], ⟨158, true, (13611/40000)⟩⟩, ⟨.polynomial 42, [62, 7, 41], ⟨15, true, (20487/62500)⟩⟩, ⟨.polynomial 43, [15, 61, 11], ⟨58, true, (228909/500000)⟩⟩, ⟨.polynomial 44, [17, 59, 8], ⟨234, true, (5182/15625)⟩⟩, ⟨.polynomial 45, [60, 59, 14], ⟨248, true, (313313/1000000)⟩⟩, ⟨.polynomial 46, [53, 52, 16], ⟨137, true, (163171/500000)⟩⟩, ⟨.polynomial 47, [18, 44, 42], ⟨569, true, (292067/1000000)⟩⟩, ⟨.polynomial 48, [69, 55, 27, 10, 36], ⟨36, true, (107291/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (107291/1000000)⟩, ⟨569, true, (292067/1000000)⟩, ⟨137, true, (163171/500000)⟩, ⟨248, true, (313313/1000000)⟩, ⟨234, true, (5182/15625)⟩, ⟨58, true, (228909/500000)⟩, ⟨15, true, (20487/62500)⟩, ⟨158, true, (13611/40000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [29, 57, 66, 58, 39], ⟨138, true, (30749/250000)⟩⟩, ⟨.polynomial 50, [63, 0, 61, 59, 28], ⟨358, true, (111027/1000000)⟩⟩, ⟨.polynomial 51, [6, 54, 67, 64, 29], ⟨245, true, (221407/1000000)⟩⟩, ⟨.polynomial 52, [64, 53, 63, 55, 29], ⟨148, true, (12303/50000)⟩⟩, ⟨.polynomial 7, [74, 56, 10, 66, 41], ⟨45, true, (112283/500000)⟩⟩, ⟨.polynomial 53, [74, 12, 10, 53, 48], ⟨578, true, (56463/500000)⟩⟩, ⟨.polynomial 54, [34, 54, 12, 8, 43], ⟨17, true, (4789/31250)⟩⟩, ⟨.polynomial 55, [69, 0, 59, 16, 68, 76, 44], ⟨47, true, (38417/200000)⟩⟩]
def state9 : List Endpoint := [⟨47, true, (38417/200000)⟩, ⟨17, true, (4789/31250)⟩, ⟨578, true, (56463/500000)⟩, ⟨45, true, (112283/500000)⟩, ⟨148, true, (12303/50000)⟩, ⟨245, true, (221407/1000000)⟩, ⟨358, true, (111027/1000000)⟩, ⟨138, true, (30749/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [55, 12, 38, 5, 39, 73, 45], ⟨249, true, (343533/1000000)⟩⟩, ⟨.polynomial 12, [65, 33, 64, 74, 11, 73, 49], ⟨167, true, (156197/1000000)⟩⟩, ⟨.polynomial 13, [66, 1, 64, 75, 40, 74, 50], ⟨169, true, (175597/1000000)⟩⟩, ⟨.polynomial 17, [85, 22, 75, 81, 27, 73, 50], ⟨46, true, (59981/500000)⟩⟩, ⟨.polynomial 57, [9, 68, 24, 41, 76, 70, 39], ⟨256, true, (34409/200000)⟩⟩, ⟨.polynomial 19, [0, 43, 14, 42, 45, 69, 50], ⟨269, true, (39633/200000)⟩⟩, ⟨.polynomial 58, [64, 16, 12, 63, 74, 62, 40], ⟨178, true, (16119/100000)⟩⟩, ⟨.polynomial 23, [85, 60, 21, 68, 43, 61, 52], ⟨79, true, (62407/500000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (62407/500000)⟩, ⟨178, true, (16119/100000)⟩, ⟨269, true, (39633/200000)⟩, ⟨256, true, (34409/200000)⟩, ⟨46, true, (59981/500000)⟩, ⟨169, true, (175597/1000000)⟩, ⟨167, true, (156197/1000000)⟩, ⟨249, true, (343533/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 24, [4, 83, 34], ⟨48, true, (13611/40000)⟩⟩, ⟨.polynomial 25, [86, 10, 65], ⟨15, true, (21203/62500)⟩⟩, ⟨.polynomial 29, [40, 5, 29], ⟨235, true, (437489/1000000)⟩⟩, ⟨.polynomial 33, [75, 74, 9], ⟨137, true, (342197/1000000)⟩⟩, ⟨.polynomial 34, [76, 74, 9], ⟨139, true, (361597/1000000)⟩⟩, ⟨.polynomial 59, [69, 15, 6], ⟨158, true, (91779/250000)⟩⟩, ⟨.polynomial 37, [26], ⟨123, true, (5182/15625)⟩⟩, ⟨.polynomial 38, [5], ⟨13, true, (21203/62500)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (21203/62500)⟩, ⟨123, true, (5182/15625)⟩, ⟨158, true, (91779/250000)⟩, ⟨139, true, (361597/1000000)⟩, ⟨137, true, (342197/1000000)⟩, ⟨235, true, (437489/1000000)⟩, ⟨15, true, (21203/62500)⟩, ⟨48, true, (13611/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [49, 79, 32, 24, 29, 22, 18], ⟨568, true, (4879/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 73, 18, 94, 99, 22, 90], ⟨247, true, (29481/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [69, 74, 19, 95, 2, 63], ⟨137, false, (289299/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 75, 20, 96, 10, 77, 23], ⟨478, true, (29929/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [71, 76, 21, 97, 33, 6], ⟨578, true, (29181/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 4, 96, 50, 104, 10, 95], ⟨236, true, (12957/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [71, 76, 14, 99, 46, 17, 16], ⟨267, true, (129891/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 44, 95, 1, 104, 101, 26], ⟨56, true, (47911/200000)⟩⟩]
def state12 : List Endpoint := [⟨56, true, (47911/200000)⟩, ⟨267, true, (129891/1000000)⟩, ⟨236, true, (12957/100000)⟩, ⟨578, true, (29181/250000)⟩, ⟨478, true, (29929/200000)⟩, ⟨137, false, (289299/500000)⟩, ⟨247, true, (29481/125000)⟩, ⟨568, true, (4879/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨56, true, (47911/200000)⟩, ⟨267, true, (129891/1000000)⟩, ⟨236, true, (12957/100000)⟩, ⟨578, true, (29181/250000)⟩, ⟨478, true, (29929/200000)⟩, ⟨137, false, (289299/500000)⟩, ⟨247, true, (29481/125000)⟩, ⟨568, true, (4879/31250)⟩, ⟨13, true, (21203/62500)⟩, ⟨123, true, (5182/15625)⟩, ⟨139, true, (361597/1000000)⟩, ⟨137, true, (342197/1000000)⟩, ⟨15, true, (21203/62500)⟩, ⟨178, true, (16119/100000)⟩, ⟨46, true, (59981/500000)⟩, ⟨167, true, (156197/1000000)⟩, ⟨47, true, (38417/200000)⟩, ⟨148, true, (12303/50000)⟩, ⟨358, true, (111027/1000000)⟩, ⟨248, true, (313313/1000000)⟩, ⟨37, true, (71107/200000)⟩, ⟨27, true, (62651/500000)⟩, ⟨356, true, (36337/250000)⟩, ⟨346, true, (14819/125000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨347, true, (3373/15625)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨34, true, (4450931087/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 20, 22, 24, 28, 30, 35, 41, 42, 43, 45, 47, 48, 55, 57, 58, 59, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 23, 60, 2, 21, 20, 16], ⟨67, true, (21477/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [25, 53, 2, 3, 20, 57, 5], ⟨468, true, (135707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [36, 47, 13, 34, 10, 14], ⟨17, true, (84471/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 18, 55, 56, 60, 29], ⟨346, true, (23997/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [9, 19, 56, 57, 62, 53, 52], ⟨456, true, (13183/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 50, 51, 53, 72, 71, 13], ⟨37, true, (385381/1000000)⟩⟩, ⟨.polynomial 42, [71, 3, 51], ⟨15, true, (177471/500000)⟩⟩, ⟨.polynomial 43, [7, 70, 14], ⟨58, true, (488683/1000000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (488683/1000000)⟩, ⟨15, true, (177471/500000)⟩, ⟨37, true, (385381/1000000)⟩, ⟨456, true, (13183/100000)⟩, ⟨346, true, (23997/200000)⟩, ⟨17, true, (84471/500000)⟩, ⟨468, true, (135707/1000000)⟩, ⟨67, true, (21477/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [10, 68, 4], ⟨234, true, (68511/200000)⟩⟩, ⟨.polynomial 45, [69, 68, 7], ⟨248, true, (321707/1000000)⟩⟩, ⟨.polynomial 60, [55, 13, 23], ⟨158, true, (185457/500000)⟩⟩, ⟨.polynomial 61, [19, 63, 5, 64, 16], ⟨36, true, (14559/125000)⟩⟩, ⟨.polynomial 49, [21, 30, 74, 66, 48], ⟨138, true, (27021/200000)⟩⟩, ⟨.polynomial 50, [71, 0, 69, 67, 42], ⟨358, true, (22629/200000)⟩⟩, ⟨.polynomial 51, [5, 63, 75, 72, 43], ⟨245, true, (56407/250000)⟩⟩, ⟨.polynomial 7, [81, 64, 8, 73, 49], ⟨45, true, (228483/1000000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (228483/1000000)⟩, ⟨245, true, (56407/250000)⟩, ⟨358, true, (22629/200000)⟩, ⟨138, true, (27021/200000)⟩, ⟨36, true, (14559/125000)⟩, ⟨158, true, (185457/500000)⟩, ⟨248, true, (321707/1000000)⟩, ⟨234, true, (68511/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 53, [81, 5, 8, 61, 56], ⟨578, true, (121629/1000000)⟩⟩, ⟨.polynomial 54, [25, 62, 10, 28, 51], ⟨17, true, (175087/1000000)⟩⟩, ⟨.polynomial 55, [76, 0, 67, 12, 75, 83, 52], ⟨47, true, (40953/200000)⟩⟩, ⟨.polynomial 56, [63, 10, 29, 4, 49, 80, 53], ⟨249, true, (175363/500000)⟩⟩, ⟨.polynomial 12, [73, 26, 72, 81, 31, 80, 57], ⟨167, true, (79873/500000)⟩⟩, ⟨.polynomial 13, [74, 1, 72, 82, 31, 81, 58], ⟨169, true, (179067/1000000)⟩⟩, ⟨.polynomial 57, [7, 75, 17, 31, 82, 76, 51], ⟨256, true, (8963/50000)⟩⟩, ⟨.polynomial 58, [70, 34, 9, 69, 79, 68, 51], ⟨178, true, (41663/250000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (41663/250000)⟩, ⟨256, true, (8963/50000)⟩, ⟨169, true, (179067/1000000)⟩, ⟨167, true, (79873/500000)⟩, ⟨249, true, (175363/500000)⟩, ⟨47, true, (40953/200000)⟩, ⟨17, true, (175087/1000000)⟩, ⟨578, true, (121629/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 62, [12, 38, 20], ⟨34, true, (356419/1000000)⟩⟩, ⟨.polynomial 25, [90, 7, 70], ⟨15, true, (361087/1000000)⟩⟩, ⟨.polynomial 29, [28, 3, 48], ⟨235, true, (227089/500000)⟩⟩, ⟨.polynomial 33, [80, 79, 6], ⟨137, true, (172873/500000)⟩⟩, ⟨.polynomial 34, [81, 79, 6], ⟨139, true, (365067/1000000)⟩⟩, ⟨.polynomial 59, [74, 12, 5], ⟨158, true, (381281/1000000)⟩⟩, ⟨.polynomial 37, [21], ⟨123, true, (68511/200000)⟩⟩, ⟨.polynomial 38, [5], ⟨13, true, (361087/1000000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (361087/1000000)⟩, ⟨123, true, (68511/200000)⟩, ⟨158, true, (381281/1000000)⟩, ⟨139, true, (365067/1000000)⟩, ⟨137, true, (172873/500000)⟩, ⟨235, true, (227089/500000)⟩, ⟨15, true, (361087/1000000)⟩, ⟨34, true, (356419/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [59, 84, 31, 20, 24, 18, 15], ⟨568, true, (40763/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 78, 15, 98, 103, 18, 94], ⟨247, true, (238541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 79, 16, 99, 9, 92, 91], ⟨347, true, (215921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [75, 80, 17, 100, 3, 69], ⟨137, false, (575507/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [76, 81, 18, 101, 28, 6], ⟨578, true, (15387/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 4, 100, 37, 108, 10, 99], ⟨236, true, (65671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [75, 34, 98, 0, 107, 104, 22], ⟨56, true, (240487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [76, 35, 99, 1, 60, 33, 20], ⟨67, true, (178871/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (178871/1000000)⟩, ⟨56, true, (240487/1000000)⟩, ⟨236, true, (65671/500000)⟩, ⟨578, true, (15387/125000)⟩, ⟨137, false, (575507/1000000)⟩, ⟨347, true, (215921/1000000)⟩, ⟨247, true, (238541/1000000)⟩, ⟨568, true, (40763/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (178871/1000000)⟩, ⟨56, true, (240487/1000000)⟩, ⟨236, true, (65671/500000)⟩, ⟨578, true, (15387/125000)⟩, ⟨137, false, (575507/1000000)⟩, ⟨347, true, (215921/1000000)⟩, ⟨247, true, (238541/1000000)⟩, ⟨568, true, (40763/250000)⟩, ⟨13, true, (361087/1000000)⟩, ⟨123, true, (68511/200000)⟩, ⟨139, true, (365067/1000000)⟩, ⟨137, true, (172873/500000)⟩, ⟨15, true, (361087/1000000)⟩, ⟨34, true, (356419/1000000)⟩, ⟨178, true, (41663/250000)⟩, ⟨256, true, (8963/50000)⟩, ⟨167, true, (79873/500000)⟩, ⟨358, true, (22629/200000)⟩, ⟨248, true, (321707/1000000)⟩, ⟨46, true, (59981/500000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 26, 30, 54, 57, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [33, 21, 15, 2, 18, 53, 44], ⟨468, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [32, 43, 12, 30, 68, 66, 65], ⟨27, true, (15673/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [33, 44, 13, 31, 10, 14], ⟨17, true, (45321/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 19, 52, 53, 57, 8], ⟨346, true, (60319/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 20, 53, 54, 59, 50, 49], ⟨456, true, (66121/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 47, 48, 50, 18, 68, 13], ⟨37, true, (19837/50000)⟩⟩, ⟨.polynomial 42, [68, 3, 48], ⟨15, true, (91821/250000)⟩⟩, ⟨.polynomial 43, [8, 67, 14], ⟨58, true, (496539/1000000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (496539/1000000)⟩, ⟨15, true, (91821/250000)⟩, ⟨37, true, (19837/50000)⟩, ⟨456, true, (66121/500000)⟩, ⟨346, true, (60319/500000)⟩, ⟨17, true, (45321/250000)⟩, ⟨27, true, (15673/125000)⟩, ⟨468, true, (137307/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [10, 65, 4], ⟨234, true, (17249/50000)⟩⟩, ⟨.polynomial 45, [66, 65, 8], ⟨248, true, (323307/1000000)⟩⟩, ⟨.polynomial 60, [52, 13, 24], ⟨158, true, (95687/250000)⟩⟩, ⟨.polynomial 61, [19, 60, 5, 61, 15], ⟨36, true, (61231/500000)⟩⟩, ⟨.polynomial 49, [21, 29, 71, 63, 45], ⟨138, true, (68843/500000)⟩⟩, ⟨.polynomial 50, [68, 0, 66, 64, 39], ⟨358, true, (28399/250000)⟩⟩, ⟨.polynomial 51, [5, 60, 72, 69, 40], ⟨245, true, (113283/500000)⟩⟩, ⟨.polynomial 7, [78, 61, 8, 70, 46], ⟨45, true, (28783/125000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (28783/125000)⟩, ⟨245, true, (113283/500000)⟩, ⟨358, true, (28399/250000)⟩, ⟨138, true, (68843/500000)⟩, ⟨36, true, (61231/500000)⟩, ⟨158, true, (95687/250000)⟩, ⟨248, true, (323307/1000000)⟩, ⟨234, true, (17249/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [78, 5, 8, 58, 53], ⟨578, true, (24883/200000)⟩⟩, ⟨.polynomial 54, [25, 59, 10, 28, 48], ⟨17, true, (36747/200000)⟩⟩, ⟨.polynomial 55, [73, 0, 64, 12, 72, 80, 49], ⟨47, true, (209639/1000000)⟩⟩, ⟨.polynomial 56, [60, 10, 29, 4, 46, 77, 50], ⟨249, true, (22017/62500)⟩⟩, ⟨.polynomial 12, [70, 26, 69, 78, 31, 77, 54], ⟨167, true, (40161/250000)⟩⟩, ⟨.polynomial 13, [71, 1, 69, 79, 31, 78, 55], ⟨169, true, (44947/250000)⟩⟩, ⟨.polynomial 57, [7, 72, 17, 31, 79, 73, 48], ⟨256, true, (181571/1000000)⟩⟩, ⟨.polynomial 58, [67, 34, 9, 66, 76, 65, 48], ⟨178, true, (41967/250000)⟩⟩]
def state20 : List Endpoint := [⟨178, true, (41967/250000)⟩, ⟨256, true, (181571/1000000)⟩, ⟨169, true, (44947/250000)⟩, ⟨167, true, (40161/250000)⟩, ⟨249, true, (22017/62500)⟩, ⟨47, true, (209639/1000000)⟩, ⟨17, true, (36747/200000)⟩, ⟨578, true, (24883/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [87, 63, 17, 71, 32, 64, 55], ⟨79, true, (68301/500000)⟩⟩, ⟨.polynomial 62, [13, 44, 21], ⟨34, true, (181531/500000)⟩⟩, ⟨.polynomial 25, [88, 8, 68], ⟨15, true, (73947/200000)⟩⟩, ⟨.polynomial 27, [89, 2, 67], ⟨59, true, (161301/500000)⟩⟩, ⟨.polynomial 29, [30, 5, 49], ⟨235, true, (458261/1000000)⟩⟩, ⟨.polynomial 33, [79, 78, 8], ⟨137, true, (86661/250000)⟩⟩, ⟨.polynomial 34, [80, 78, 8], ⟨139, true, (91447/250000)⟩⟩, ⟨.polynomial 59, [73, 14, 7], ⟨158, true, (385283/1000000)⟩⟩]
def state21 : List Endpoint := [⟨158, true, (385283/1000000)⟩, ⟨139, true, (91447/250000)⟩, ⟨137, true, (86661/250000)⟩, ⟨235, true, (458261/1000000)⟩, ⟨59, true, (161301/500000)⟩, ⟨15, true, (73947/200000)⟩, ⟨34, true, (181531/500000)⟩, ⟨79, true, (68301/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [23], ⟨123, true, (17249/50000)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (73947/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 83, 34, 22, 26, 20, 17], ⟨568, true, (2577/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 77, 17, 97, 101, 20, 93], ⟨247, true, (239481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 78, 18, 98, 10, 91, 90], ⟨347, true, (216861/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [74, 79, 19, 99, 3, 68], ⟨137, false, (143571/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [75, 80, 20, 100, 30, 6], ⟨578, true, (124773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 4, 99, 40, 106, 10, 98], ⟨236, true, (5271/40000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (5271/40000)⟩, ⟨578, true, (124773/1000000)⟩, ⟨137, false, (143571/250000)⟩, ⟨347, true, (216861/1000000)⟩, ⟨247, true, (239481/1000000)⟩, ⟨568, true, (2577/15625)⟩, ⟨13, true, (73947/200000)⟩, ⟨123, true, (17249/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (5271/40000)⟩, ⟨578, true, (124773/1000000)⟩, ⟨137, false, (143571/250000)⟩, ⟨347, true, (216861/1000000)⟩, ⟨247, true, (239481/1000000)⟩, ⟨568, true, (2577/15625)⟩, ⟨13, true, (73947/200000)⟩, ⟨123, true, (17249/50000)⟩, ⟨139, true, (91447/250000)⟩, ⟨137, true, (86661/250000)⟩, ⟨59, true, (161301/500000)⟩, ⟨15, true, (73947/200000)⟩, ⟨34, true, (181531/500000)⟩, ⟨178, true, (41967/250000)⟩, ⟨256, true, (181571/1000000)⟩, ⟨167, true, (40161/250000)⟩, ⟨47, true, (209639/1000000)⟩, ⟨45, true, (28783/125000)⟩, ⟨358, true, (28399/250000)⟩, ⟨248, true, (323307/1000000)⟩, ⟨37, true, (19837/50000)⟩, ⟨346, true, (60319/500000)⟩, ⟨27, true, (15673/125000)⟩, ⟨46, true, (59981/500000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 21, 24, 26, 30, 34, 36, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 21, 61, 0, 69, 67, 17], ⟨56, true, (120443/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 22, 62, 1, 23, 21, 17], ⟨67, true, (36321/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 23, 63, 2, 34, 35, 51], ⟨567, true, (106143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [40, 28, 17, 3, 22, 60, 51], ⟨468, true, (137617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 50, 13, 37, 75, 73, 72], ⟨27, true, (31367/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [40, 51, 14, 38, 11, 16], ⟨17, true, (37201/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 21, 59, 60, 64, 9], ⟨346, true, (121047/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [9, 22, 60, 61, 66, 57, 56], ⟨456, true, (66189/500000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (66189/500000)⟩, ⟨346, true, (121047/1000000)⟩, ⟨17, true, (37201/200000)⟩, ⟨27, true, (31367/250000)⟩, ⟨468, true, (137617/1000000)⟩, ⟨567, true, (106143/1000000)⟩, ⟨67, true, (36321/200000)⟩, ⟨56, true, (120443/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 54, 55, 57, 20, 75, 14], ⟨37, true, (12577/31250)⟩⟩, ⟨.polynomial 42, [75, 3, 55], ⟨15, true, (74401/200000)⟩⟩, ⟨.polynomial 43, [9, 74, 15], ⟨58, true, (249407/500000)⟩⟩, ⟨.polynomial 44, [11, 72, 4], ⟨234, true, (172911/500000)⟩⟩, ⟨.polynomial 45, [73, 72, 8], ⟨248, true, (323617/1000000)⟩⟩, ⟨.polynomial 60, [59, 14, 26], ⟨158, true, (385641/1000000)⟩⟩, ⟨.polynomial 47, [11, 58, 56], ⟨569, true, (292143/1000000)⟩⟩, ⟨.polynomial 61, [21, 68, 6, 69, 17], ⟨36, true, (2501/20000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (2501/20000)⟩, ⟨569, true, (292143/1000000)⟩, ⟨158, true, (385641/1000000)⟩, ⟨248, true, (323617/1000000)⟩, ⟨234, true, (172911/500000)⟩, ⟨58, true, (249407/500000)⟩, ⟨15, true, (74401/200000)⟩, ⟨37, true, (12577/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [23, 34, 79, 71, 53], ⟨138, true, (138259/1000000)⟩⟩, ⟨.polynomial 50, [76, 0, 74, 72, 47], ⟨358, true, (3553/31250)⟩⟩, ⟨.polynomial 51, [6, 68, 80, 77, 48], ⟨245, true, (56723/250000)⟩⟩, ⟨.polynomial 7, [86, 69, 9, 78, 54], ⟨45, true, (46189/200000)⟩⟩, ⟨.polynomial 53, [86, 6, 9, 66, 61], ⟨578, true, (62573/500000)⟩⟩, ⟨.polynomial 54, [27, 67, 11, 30, 56], ⟨17, true, (93453/500000)⟩⟩, ⟨.polynomial 55, [81, 0, 72, 13, 80, 88, 57], ⟨47, true, (52981/250000)⟩⟩, ⟨.polynomial 56, [68, 11, 31, 4, 54, 85, 58], ⟨249, true, (70537/200000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (70537/200000)⟩, ⟨47, true, (52981/250000)⟩, ⟨17, true, (93453/500000)⟩, ⟨578, true, (62573/500000)⟩, ⟨45, true, (46189/200000)⟩, ⟨245, true, (56723/250000)⟩, ⟨358, true, (3553/31250)⟩, ⟨138, true, (138259/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 12, [78, 28, 77, 86, 33, 85, 62], ⟨167, true, (40227/250000)⟩⟩, ⟨.polynomial 13, [79, 1, 77, 87, 33, 86, 63], ⟨169, true, (179951/1000000)⟩⟩, ⟨.polynomial 63, [25, 34, 11, 32, 36, 80, 61], ⟨69, true, (129379/500000)⟩⟩, ⟨.polynomial 57, [8, 81, 19, 34, 88, 82, 57], ⟨256, true, (182123/1000000)⟩⟩, ⟨.polynomial 58, [76, 37, 10, 75, 85, 74, 57], ⟨178, true, (168171/1000000)⟩⟩, ⟨.polynomial 64, [88, 3, 79, 81, 87, 14, 64], ⟨469, true, (116519/500000)⟩⟩, ⟨.polynomial 23, [97, 73, 20, 81, 36, 74, 65], ⟨79, true, (5521/40000)⟩⟩, ⟨.polynomial 62, [15, 54, 24], ⟨34, true, (366059/1000000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (366059/1000000)⟩, ⟨79, true, (5521/40000)⟩, ⟨469, true, (116519/500000)⟩, ⟨178, true, (168171/1000000)⟩, ⟨256, true, (182123/1000000)⟩, ⟨69, true, (129379/500000)⟩, ⟨169, true, (179951/1000000)⟩, ⟨167, true, (40227/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [98, 10, 78], ⟨15, true, (186453/500000)⟩⟩, ⟨.polynomial 27, [99, 2, 77], ⟨59, true, (12961/40000)⟩⟩, ⟨.polynomial 29, [34, 6, 59], ⟨235, true, (229623/500000)⟩⟩, ⟨.polynomial 33, [89, 88, 10], ⟨137, true, (86727/250000)⟩⟩, ⟨.polynomial 34, [90, 88, 10], ⟨139, true, (365951/1000000)⟩⟩, ⟨.polynomial 59, [83, 16, 8], ⟨158, true, (386317/1000000)⟩⟩, ⟨.polynomial 37, [26], ⟨123, true, (172911/500000)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (186453/500000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (186453/500000)⟩, ⟨123, true, (172911/500000)⟩, ⟨158, true, (386317/1000000)⟩, ⟨139, true, (365951/1000000)⟩, ⟨137, true, (86727/250000)⟩, ⟨235, true, (229623/500000)⟩, ⟨59, true, (12961/40000)⟩, ⟨15, true, (186453/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨13, true, (186453/500000)⟩, ⟨123, true, (172911/500000)⟩, ⟨158, true, (386317/1000000)⟩, ⟨139, true, (365951/1000000)⟩, ⟨137, true, (86727/250000)⟩, ⟨235, true, (229623/500000)⟩, ⟨59, true, (12961/40000)⟩, ⟨15, true, (186453/500000)⟩, ⟨34, true, (366059/1000000)⟩, ⟨79, true, (5521/40000)⟩, ⟨469, true, (116519/500000)⟩, ⟨178, true, (168171/1000000)⟩, ⟨256, true, (182123/1000000)⟩, ⟨69, true, (129379/500000)⟩, ⟨167, true, (40227/250000)⟩, ⟨47, true, (52981/250000)⟩, ⟨17, true, (93453/500000)⟩, ⟨578, true, (62573/500000)⟩, ⟨45, true, (46189/200000)⟩, ⟨245, true, (56723/250000)⟩, ⟨358, true, (3553/31250)⟩, ⟨36, true, (2501/20000)⟩, ⟨248, true, (323617/1000000)⟩, ⟨58, true, (249407/500000)⟩, ⟨37, true, (12577/31250)⟩, ⟨456, true, (66189/500000)⟩, ⟨346, true, (121047/1000000)⟩, ⟨27, true, (31367/250000)⟩, ⟨67, true, (36321/200000)⟩, ⟨56, true, (120443/500000)⟩, ⟨46, true, (59981/500000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 27, 29, 31, 32, 33, 35, 38, 39, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [35, 60, 28, 21, 23, 20, 17], ⟨568, true, (165457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 54, 17, 74, 78, 20, 70], ⟨247, true, (119913/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 55, 18, 75, 10, 68, 67], ⟨347, true, (43457/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [51, 56, 19, 76, 3, 45], ⟨137, false, (114767/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [52, 57, 20, 77, 27, 6], ⟨578, true, (62621/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 4, 76, 34, 83, 10, 75], ⟨236, true, (3297/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 57, 15, 79, 36, 31, 16], ⟨467, true, (138569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [52, 33, 75, 1, 83, 81, 25], ⟨56, true, (120517/500000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (120517/500000)⟩, ⟨467, true, (138569/1000000)⟩, ⟨236, true, (3297/25000)⟩, ⟨578, true, (62621/500000)⟩, ⟨137, false, (114767/200000)⟩, ⟨347, true, (43457/200000)⟩, ⟨247, true, (119913/500000)⟩, ⟨568, true, (165457/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 34, 76, 2, 35, 32, 23], ⟨67, true, (45741/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 35, 77, 3, 48, 49, 65], ⟨567, true, (53073/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [54, 42, 22, 4, 32, 74, 65], ⟨468, true, (137677/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [53, 64, 15, 51, 89, 87, 86], ⟨27, true, (125493/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [54, 65, 16, 52, 12, 19], ⟨17, true, (187713/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 27, 73, 74, 13, 37], ⟨36, true, (62831/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 28, 74, 75, 79, 11], ⟨346, true, (12121/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [11, 29, 75, 76, 81, 72, 71], ⟨456, true, (16553/125000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (16553/125000)⟩, ⟨346, true, (12121/100000)⟩, ⟨36, true, (62831/500000)⟩, ⟨17, true, (187713/1000000)⟩, ⟨27, true, (125493/1000000)⟩, ⟨468, true, (137677/1000000)⟩, ⟨567, true, (53073/500000)⟩, ⟨67, true, (45741/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 69, 70, 72, 24, 90, 16], ⟨37, true, (202451/500000)⟩⟩, ⟨.polynomial 0, [3, 30, 76], ⟨39, true, (23871/50000)⟩⟩, ⟨.polynomial 42, [91, 5, 71], ⟨15, true, (373713/1000000)⟩⟩, ⟨.polynomial 43, [11, 90, 18], ⟨58, true, (499491/1000000)⟩⟩, ⟨.polynomial 44, [14, 88, 5], ⟨234, true, (34609/100000)⟩⟩, ⟨.polynomial 45, [89, 88, 10], ⟨248, true, (323677/1000000)⟩⟩, ⟨.polynomial 60, [75, 17, 33], ⟨158, true, (386413/1000000)⟩⟩, ⟨.polynomial 47, [13, 74, 72], ⟨569, true, (146073/500000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (146073/500000)⟩, ⟨158, true, (386413/1000000)⟩, ⟨248, true, (323677/1000000)⟩, ⟨234, true, (34609/100000)⟩, ⟨58, true, (499491/1000000)⟩, ⟨15, true, (373713/1000000)⟩, ⟨39, true, (23871/50000)⟩, ⟨37, true, (202451/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [24, 84, 7, 85, 20], ⟨36, true, (126057/1000000)⟩⟩, ⟨.polynomial 49, [26, 45, 95, 87, 69], ⟨138, true, (2163/15625)⟩⟩, ⟨.polynomial 50, [92, 0, 90, 88, 63], ⟨358, true, (113727/1000000)⟩⟩, ⟨.polynomial 51, [6, 84, 96, 93, 64], ⟨245, true, (56749/250000)⟩⟩, ⟨.polynomial 7, [102, 85, 9, 94, 70], ⟨45, true, (28899/125000)⟩⟩, ⟨.polynomial 53, [102, 6, 9, 82, 77], ⟨578, true, (125351/1000000)⟩⟩, ⟨.polynomial 54, [30, 83, 11, 34, 72], ⟨17, true, (94017/500000)⟩⟩, ⟨.polynomial 55, [97, 0, 88, 14, 96, 104, 73], ⟨47, true, (42573/200000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (42573/200000)⟩, ⟨17, true, (94017/500000)⟩, ⟨578, true, (125351/1000000)⟩, ⟨45, true, (28899/125000)⟩, ⟨245, true, (56749/250000)⟩, ⟨358, true, (113727/1000000)⟩, ⟨138, true, (2163/15625)⟩, ⟨36, true, (126057/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨47, true, (42573/200000)⟩, ⟨17, true, (94017/500000)⟩, ⟨578, true, (125351/1000000)⟩, ⟨45, true, (28899/125000)⟩, ⟨245, true, (56749/250000)⟩, ⟨358, true, (113727/1000000)⟩, ⟨36, true, (126057/1000000)⟩, ⟨569, true, (146073/500000)⟩, ⟨248, true, (323677/1000000)⟩, ⟨234, true, (34609/100000)⟩, ⟨58, true, (499491/1000000)⟩, ⟨15, true, (373713/1000000)⟩, ⟨39, true, (23871/50000)⟩, ⟨37, true, (202451/500000)⟩, ⟨456, true, (16553/125000)⟩, ⟨346, true, (12121/100000)⟩, ⟨27, true, (125493/1000000)⟩, ⟨468, true, (137677/1000000)⟩, ⟨67, true, (45741/250000)⟩, ⟨56, true, (120517/500000)⟩, ⟨467, true, (138569/1000000)⟩, ⟨236, true, (3297/25000)⟩, ⟨247, true, (119913/500000)⟩, ⟨13, true, (186453/500000)⟩, ⟨123, true, (172911/500000)⟩, ⟨139, true, (365951/1000000)⟩, ⟨137, true, (86727/250000)⟩, ⟨59, true, (12961/40000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 30, 32, 33, 35, 36, 38, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [49, 9, 25, 4, 35, 66, 39], ⟨249, true, (352799/1000000)⟩⟩, ⟨.polynomial 12, [59, 23, 58, 67, 27, 66, 43], ⟨167, true, (40249/250000)⟩⟩, ⟨.polynomial 13, [60, 1, 58, 68, 27, 67, 44], ⟨169, true, (179991/1000000)⟩⟩, ⟨.polynomial 63, [22, 28, 10, 26, 30, 61, 42], ⟨69, true, (260077/1000000)⟩⟩, ⟨.polynomial 57, [8, 62, 18, 28, 69, 63, 38], ⟨256, true, (182313/1000000)⟩⟩, ⟨.polynomial 65, [70, 31, 25, 29, 27, 63, 39], ⟨267, true, (2221/15625)⟩⟩, ⟨.polynomial 66, [80, 62, 71, 18, 37, 66, 46], ⟨46, true, (60071/500000)⟩⟩, ⟨.polynomial 58, [59, 33, 12, 58, 68, 57, 40], ⟨178, true, (168261/1000000)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (168261/1000000)⟩, ⟨46, true, (60071/500000)⟩, ⟨267, true, (2221/15625)⟩, ⟨256, true, (182313/1000000)⟩, ⟨69, true, (260077/1000000)⟩, ⟨169, true, (179991/1000000)⟩, ⟨167, true, (40249/250000)⟩, ⟨249, true, (352799/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [71, 5, 62, 64, 70, 15, 47], ⟨469, true, (46609/200000)⟩⟩, ⟨.polynomial 23, [80, 56, 20, 64, 32, 57, 48], ⟨79, true, (8659/62500)⟩⟩, ⟨.polynomial 62, [16, 3, 25], ⟨34, true, (367409/1000000)⟩⟩, ⟨.polynomial 24, [4, 79, 28], ⟨48, true, (350819/1000000)⟩⟩, ⟨.polynomial 25, [82, 13, 62], ⟨15, true, (187017/500000)⟩⟩, ⟨.polynomial 27, [83, 3, 61], ⟨59, true, (5071/15625)⟩⟩, ⟨.polynomial 29, [35, 9, 43], ⟨235, true, (459541/1000000)⟩⟩, ⟨.polynomial 33, [73, 72, 13], ⟨137, true, (86749/250000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (86749/250000)⟩, ⟨235, true, (459541/1000000)⟩, ⟨59, true, (5071/15625)⟩, ⟨15, true, (187017/500000)⟩, ⟨48, true, (350819/1000000)⟩, ⟨34, true, (367409/1000000)⟩, ⟨79, true, (8659/62500)⟩, ⟨469, true, (46609/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [74, 72, 13], ⟨139, true, (365991/1000000)⟩⟩, ⟨.polynomial 59, [67, 19, 9], ⟨158, true, (96653/250000)⟩⟩, ⟨.polynomial 37, [27], ⟨123, true, (34609/100000)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (187017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 77, 38, 26, 30, 25, 22], ⟨568, true, (82809/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 71, 22, 91, 95, 25, 87], ⟨247, true, (119973/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 72, 23, 92, 11, 85, 84], ⟨347, true, (54369/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 73, 24, 93, 3, 62], ⟨137, false, (22947/40000)⟩⟩]
def state34 : List Endpoint := [⟨137, false, (22947/40000)⟩, ⟨347, true, (54369/250000)⟩, ⟨247, true, (119973/500000)⟩, ⟨568, true, (82809/500000)⟩, ⟨13, true, (187017/500000)⟩, ⟨123, true, (34609/100000)⟩, ⟨158, true, (96653/250000)⟩, ⟨139, true, (365991/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 74, 25, 94, 12, 76, 52], ⟨478, true, (151137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [70, 75, 26, 95, 35, 7], ⟨578, true, (125379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 5, 94, 45, 101, 11, 93], ⟨236, true, (131911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [70, 75, 17, 97, 20, 41, 18], ⟨467, true, (69353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 43, 93, 1, 101, 99, 31], ⟨56, true, (3767/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 44, 94, 2, 45, 42, 29], ⟨67, true, (183527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 45, 95, 3, 66, 67, 83], ⟨567, true, (26537/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [61, 88, 25, 4, 39, 92, 6], ⟨468, true, (34423/250000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (34423/250000)⟩, ⟨567, true, (26537/250000)⟩, ⟨67, true, (183527/1000000)⟩, ⟨56, true, (3767/15625)⟩, ⟨467, true, (69353/500000)⟩, ⟨236, true, (131911/1000000)⟩, ⟨578, true, (125379/1000000)⟩, ⟨478, true, (151137/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨468, true, (34423/250000)⟩, ⟨567, true, (26537/250000)⟩, ⟨67, true, (183527/1000000)⟩, ⟨56, true, (3767/15625)⟩, ⟨467, true, (69353/500000)⟩, ⟨236, true, (131911/1000000)⟩, ⟨578, true, (125379/1000000)⟩, ⟨137, false, (22947/40000)⟩, ⟨347, true, (54369/250000)⟩, ⟨247, true, (119973/500000)⟩, ⟨568, true, (82809/500000)⟩, ⟨13, true, (187017/500000)⟩, ⟨123, true, (34609/100000)⟩, ⟨139, true, (365991/1000000)⟩, ⟨137, true, (86749/250000)⟩, ⟨59, true, (5071/15625)⟩, ⟨15, true, (187017/500000)⟩, ⟨34, true, (367409/1000000)⟩, ⟨178, true, (168261/1000000)⟩, ⟨69, true, (260077/1000000)⟩, ⟨167, true, (40249/250000)⟩, ⟨358, true, (113727/1000000)⟩, ⟨37, true, (202451/500000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 24, 28, 30, 37, 45, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 45, 14, 32, 70, 68, 67], ⟨27, true, (125501/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [35, 46, 15, 33, 12, 17], ⟨17, true, (188319/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 22, 54, 55, 13, 24], ⟨36, true, (5051/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 23, 55, 56, 60, 11], ⟨346, true, (4851/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [11, 24, 56, 57, 62, 53, 52], ⟨456, true, (3311/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 50, 51, 53, 22, 71, 16], ⟨37, true, (405941/1000000)⟩⟩, ⟨.polynomial 0, [3, 25, 57], ⟨39, true, (59919/125000)⟩⟩, ⟨.polynomial 42, [72, 5, 52], ⟨15, true, (374319/1000000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (374319/1000000)⟩, ⟨39, true, (59919/125000)⟩, ⟨37, true, (405941/1000000)⟩, ⟨456, true, (3311/25000)⟩, ⟨346, true, (4851/40000)⟩, ⟨36, true, (5051/40000)⟩, ⟨17, true, (188319/1000000)⟩, ⟨27, true, (125501/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [11, 71, 18], ⟨58, true, (249853/500000)⟩⟩, ⟨.polynomial 44, [14, 69, 5], ⟨234, true, (173093/500000)⟩⟩, ⟨.polynomial 45, [70, 69, 10], ⟨248, true, (80923/250000)⟩⟩, ⟨.polynomial 60, [56, 17, 29], ⟨158, true, (4833/12500)⟩⟩, ⟨.polynomial 47, [13, 55, 53], ⟨569, true, (73037/250000)⟩⟩, ⟨.polynomial 61, [24, 65, 7, 66, 20], ⟨36, true, (126443/1000000)⟩⟩, ⟨.polynomial 49, [26, 35, 76, 68, 50], ⟨138, true, (138487/1000000)⟩⟩, ⟨.polynomial 50, [73, 0, 71, 69, 44], ⟨358, true, (14217/125000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (14217/125000)⟩, ⟨138, true, (138487/1000000)⟩, ⟨36, true, (126443/1000000)⟩, ⟨569, true, (73037/250000)⟩, ⟨158, true, (4833/12500)⟩, ⟨248, true, (80923/250000)⟩, ⟨234, true, (173093/500000)⟩, ⟨58, true, (249853/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [6, 65, 77, 74, 45], ⟨245, true, (227033/1000000)⟩⟩, ⟨.polynomial 7, [83, 66, 9, 75, 51], ⟨45, true, (231279/1000000)⟩⟩, ⟨.polynomial 53, [83, 6, 9, 63, 58], ⟨578, true, (125413/1000000)⟩⟩, ⟨.polynomial 54, [30, 64, 11, 33, 53], ⟨17, true, (11777/62500)⟩⟩, ⟨.polynomial 55, [78, 0, 69, 14, 77, 85, 54], ⟨47, true, (106627/500000)⟩⟩, ⟨.polynomial 56, [65, 11, 34, 4, 51, 82, 55], ⟨249, true, (70567/200000)⟩⟩, ⟨.polynomial 12, [75, 31, 74, 83, 36, 82, 59], ⟨167, true, (80513/500000)⟩⟩, ⟨.polynomial 13, [76, 1, 74, 84, 36, 83, 60], ⟨169, true, (90001/500000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (90001/500000)⟩, ⟨167, true, (80513/500000)⟩, ⟨249, true, (70567/200000)⟩, ⟨47, true, (106627/500000)⟩, ⟨17, true, (11777/62500)⟩, ⟨578, true, (125413/1000000)⟩, ⟨45, true, (231279/1000000)⟩, ⟨245, true, (227033/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 63, [27, 37, 11, 35, 39, 77, 58], ⟨69, true, (4071/15625)⟩⟩, ⟨.polynomial 57, [8, 78, 20, 37, 85, 79, 54], ⟨256, true, (91187/500000)⟩⟩, ⟨.polynomial 65, [86, 40, 30, 38, 35, 79, 55], ⟨267, true, (8893/62500)⟩⟩, ⟨.polynomial 66, [96, 78, 87, 20, 53, 82, 62], ⟨46, true, (120381/1000000)⟩⟩, ⟨.polynomial 58, [75, 42, 12, 74, 84, 73, 56], ⟨178, true, (168291/1000000)⟩⟩, ⟨.polynomial 64, [87, 5, 78, 80, 86, 16, 63], ⟨469, true, (29131/125000)⟩⟩, ⟨.polynomial 23, [96, 72, 22, 80, 41, 73, 64], ⟨79, true, (17341/125000)⟩⟩, ⟨.polynomial 62, [17, 3, 27], ⟨34, true, (368099/1000000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (368099/1000000)⟩, ⟨79, true, (17341/125000)⟩, ⟨469, true, (29131/125000)⟩, ⟨178, true, (168291/1000000)⟩, ⟨46, true, (120381/1000000)⟩, ⟨267, true, (8893/62500)⟩, ⟨256, true, (91187/500000)⟩, ⟨69, true, (4071/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [4, 95, 32], ⟨48, true, (351073/1000000)⟩⟩, ⟨.polynomial 25, [98, 13, 78], ⟨15, true, (11701/31250)⟩⟩, ⟨.polynomial 27, [99, 3, 77], ⟨59, true, (40591/125000)⟩⟩, ⟨.polynomial 29, [40, 9, 59], ⟨235, true, (459633/1000000)⟩⟩, ⟨.polynomial 33, [89, 88, 13], ⟨137, true, (173513/500000)⟩⟩, ⟨.polynomial 34, [90, 88, 13], ⟨139, true, (183001/500000)⟩⟩, ⟨.polynomial 59, [83, 19, 9], ⟨158, true, (24169/62500)⟩⟩, ⟨.polynomial 37, [29], ⟨123, true, (173093/500000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (173093/500000)⟩, ⟨158, true, (24169/62500)⟩, ⟨139, true, (183001/500000)⟩, ⟨137, true, (173513/500000)⟩, ⟨235, true, (459633/1000000)⟩, ⟨59, true, (40591/125000)⟩, ⟨15, true, (11701/31250)⟩, ⟨48, true, (351073/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [6], ⟨13, true, (11701/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [68, 93, 43, 27, 32, 25, 22], ⟨568, true, (165669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [82, 87, 22, 107, 111, 25, 103], ⟨247, true, (239989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 88, 23, 108, 11, 101, 100], ⟨347, true, (108787/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [84, 89, 24, 109, 3, 78], ⟨137, false, (573619/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 90, 25, 110, 12, 92, 68], ⟨478, true, (151173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 91, 26, 111, 37, 7], ⟨578, true, (125423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 5, 110, 50, 117, 11, 109], ⟨236, true, (131921/1000000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (131921/1000000)⟩, ⟨578, true, (125423/1000000)⟩, ⟨478, true, (151173/1000000)⟩, ⟨137, false, (573619/1000000)⟩, ⟨347, true, (108787/500000)⟩, ⟨247, true, (239989/1000000)⟩, ⟨568, true, (165669/1000000)⟩, ⟨13, true, (11701/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨236, true, (131921/1000000)⟩, ⟨578, true, (125423/1000000)⟩, ⟨478, true, (151173/1000000)⟩, ⟨137, false, (573619/1000000)⟩, ⟨347, true, (108787/500000)⟩, ⟨247, true, (239989/1000000)⟩, ⟨568, true, (165669/1000000)⟩, ⟨13, true, (11701/31250)⟩, ⟨123, true, (173093/500000)⟩, ⟨139, true, (183001/500000)⟩, ⟨137, true, (173513/500000)⟩, ⟨59, true, (40591/125000)⟩, ⟨15, true, (11701/31250)⟩, ⟨34, true, (368099/1000000)⟩, ⟨79, true, (17341/125000)⟩, ⟨469, true, (29131/125000)⟩, ⟨178, true, (168291/1000000)⟩, ⟨46, true, (120381/1000000)⟩, ⟨267, true, (8893/62500)⟩, ⟨69, true, (4071/15625)⟩, ⟨167, true, (80513/500000)⟩, ⟨47, true, (106627/500000)⟩, ⟨45, true, (231279/1000000)⟩, ⟨358, true, (14217/125000)⟩, ⟨569, true, (73037/250000)⟩, ⟨248, true, (80923/250000)⟩, ⟨37, true, (405941/1000000)⟩, ⟨456, true, (3311/25000)⟩, ⟨346, true, (4851/40000)⟩, ⟨27, true, (125501/1000000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (90691/250000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 27, 30, 32, 35, 37, 42, 43, 44, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [45, 50, 14, 72, 17, 27, 15], ⟨467, true, (34717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 29, 68, 1, 76, 74, 23], ⟨56, true, (120553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 30, 69, 2, 31, 28, 23], ⟨67, true, (91881/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [35, 62, 21, 3, 28, 66, 5], ⟨468, true, (68851/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 56, 14, 43, 81, 79, 78], ⟨27, true, (1961/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [46, 57, 15, 44, 12, 17], ⟨17, true, (47133/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 26, 65, 66, 13, 32], ⟨36, true, (3163/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 27, 66, 67, 71, 11], ⟨346, true, (121303/1000000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (121303/1000000)⟩, ⟨36, true, (3163/25000)⟩, ⟨17, true, (47133/250000)⟩, ⟨27, true, (1961/15625)⟩, ⟨468, true, (68851/500000)⟩, ⟨67, true, (91881/500000)⟩, ⟨56, true, (120553/500000)⟩, ⟨467, true, (34717/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [11, 28, 67, 68, 73, 64, 63], ⟨456, true, (26489/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 61, 62, 64, 22, 82, 16], ⟨37, true, (101609/250000)⟩⟩, ⟨.polynomial 0, [3, 29, 68], ⟨39, true, (7501/15625)⟩⟩, ⟨.polynomial 42, [83, 5, 63], ⟨15, true, (93633/250000)⟩⟩, ⟨.polynomial 43, [10, 82, 18], ⟨58, true, (19991/40000)⟩⟩, ⟨.polynomial 44, [13, 80, 5], ⟨234, true, (21639/62500)⟩⟩, ⟨.polynomial 45, [81, 80, 10], ⟨248, true, (161851/500000)⟩⟩, ⟨.polynomial 60, [67, 16, 31], ⟨158, true, (193357/500000)⟩⟩]
def state43 : List Endpoint := [⟨158, true, (193357/500000)⟩, ⟨248, true, (161851/500000)⟩, ⟨234, true, (21639/62500)⟩, ⟨58, true, (19991/40000)⟩, ⟨15, true, (93633/250000)⟩, ⟨39, true, (7501/15625)⟩, ⟨37, true, (101609/250000)⟩, ⟨456, true, (26489/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 61, [23, 75, 6, 76, 19], ⟨36, true, (633/5000)⟩⟩, ⟨.polynomial 49, [25, 40, 86, 78, 60], ⟨138, true, (69253/500000)⟩⟩, ⟨.polynomial 50, [83, 0, 81, 79, 54], ⟨358, true, (5687/50000)⟩⟩, ⟨.polynomial 51, [5, 75, 87, 84, 55], ⟨245, true, (227047/1000000)⟩⟩, ⟨.polynomial 7, [93, 76, 8, 85, 61], ⟨45, true, (23131/100000)⟩⟩, ⟨.polynomial 53, [93, 5, 8, 73, 68], ⟨578, true, (62717/500000)⟩⟩, ⟨.polynomial 54, [29, 74, 10, 32, 63], ⟨17, true, (47143/250000)⟩⟩, ⟨.polynomial 55, [88, 0, 79, 13, 87, 95, 64], ⟨47, true, (213433/1000000)⟩⟩]
def state44 : List Endpoint := [⟨47, true, (213433/1000000)⟩, ⟨17, true, (47143/250000)⟩, ⟨578, true, (62717/500000)⟩, ⟨45, true, (23131/100000)⟩, ⟨245, true, (227047/1000000)⟩, ⟨358, true, (5687/50000)⟩, ⟨138, true, (69253/500000)⟩, ⟨36, true, (633/5000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [75, 10, 33, 4, 61, 92, 65], ⟨249, true, (22053/62500)⟩⟩, ⟨.polynomial 12, [85, 30, 84, 93, 35, 92, 69], ⟨167, true, (161037/1000000)⟩⟩, ⟨.polynomial 13, [86, 1, 84, 94, 35, 93, 70], ⟨169, true, (90003/500000)⟩⟩, ⟨.polynomial 63, [25, 36, 51, 34, 38, 87, 68], ⟨69, true, (260707/1000000)⟩⟩, ⟨.polynomial 57, [8, 88, 19, 36, 95, 89, 64], ⟨256, true, (45599/250000)⟩⟩, ⟨.polynomial 65, [96, 39, 28, 37, 34, 89, 65], ⟨267, true, (71197/500000)⟩⟩, ⟨.polynomial 66, [106, 88, 97, 19, 63, 92, 72], ⟨46, true, (120469/1000000)⟩⟩, ⟨.polynomial 58, [85, 41, 12, 84, 94, 83, 66], ⟨178, true, (168301/1000000)⟩⟩]
def state45 : List Endpoint := [⟨178, true, (168301/1000000)⟩, ⟨46, true, (120469/1000000)⟩, ⟨267, true, (71197/500000)⟩, ⟨256, true, (45599/250000)⟩, ⟨69, true, (260707/1000000)⟩, ⟨169, true, (90003/500000)⟩, ⟨167, true, (161037/1000000)⟩, ⟨249, true, (22053/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨178, true, (168301/1000000)⟩, ⟨46, true, (120469/1000000)⟩, ⟨267, true, (71197/500000)⟩, ⟨256, true, (45599/250000)⟩, ⟨69, true, (260707/1000000)⟩, ⟨169, true, (90003/500000)⟩, ⟨167, true, (161037/1000000)⟩, ⟨47, true, (213433/1000000)⟩, ⟨17, true, (47143/250000)⟩, ⟨578, true, (62717/500000)⟩, ⟨45, true, (23131/100000)⟩, ⟨245, true, (227047/1000000)⟩, ⟨358, true, (5687/50000)⟩, ⟨36, true, (633/5000)⟩, ⟨248, true, (161851/500000)⟩, ⟨234, true, (21639/62500)⟩, ⟨58, true, (19991/40000)⟩, ⟨15, true, (93633/250000)⟩, ⟨37, true, (101609/250000)⟩, ⟨456, true, (26489/200000)⟩, ⟨346, true, (121303/1000000)⟩, ⟨27, true, (1961/15625)⟩, ⟨468, true, (68851/500000)⟩, ⟨67, true, (91881/500000)⟩, ⟨56, true, (120553/500000)⟩, ⟨236, true, (131921/1000000)⟩, ⟨13, true, (11701/31250)⟩, ⟨569, true, (73037/250000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨134, false, (721/1000)⟩, ⟨257, true, (24711/250000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨59, false, (41078931027/62500000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17485567/100000000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 27, 28, 29, 30, 32, 39, 56, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [61, 5, 52, 54, 60, 27, 37], ⟨469, true, (233049/1000000)⟩⟩, ⟨.polynomial 23, [70, 46, 18, 54, 27, 47, 38], ⟨79, true, (138793/1000000)⟩⟩, ⟨.polynomial 62, [15, 3, 22], ⟨34, true, (92093/250000)⟩⟩, ⟨.polynomial 24, [4, 69, 25], ⟨48, true, (351171/1000000)⟩⟩, ⟨.polynomial 25, [72, 12, 52], ⟨15, true, (93643/250000)⟩⟩, ⟨.polynomial 27, [73, 3, 51], ⟨59, true, (324793/1000000)⟩⟩, ⟨.polynomial 29, [31, 9, 35], ⟨235, true, (91933/200000)⟩⟩, ⟨.polynomial 33, [63, 62, 13], ⟨137, true, (347037/1000000)⟩⟩]
def state46 : List Endpoint := [⟨137, true, (347037/1000000)⟩, ⟨235, true, (91933/200000)⟩, ⟨59, true, (324793/1000000)⟩, ⟨15, true, (93643/250000)⟩, ⟨48, true, (351171/1000000)⟩, ⟨34, true, (92093/250000)⟩, ⟨79, true, (138793/1000000)⟩, ⟨469, true, (233049/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [64, 62, 13], ⟨139, true, (183003/500000)⟩⟩, ⟨.polynomial 59, [57, 18, 9], ⟨158, true, (77347/200000)⟩⟩, ⟨.polynomial 37, [25], ⟨123, true, (21639/62500)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (93643/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [44, 67, 35, 25, 28, 24, 21], ⟨568, true, (165687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 61, 21, 81, 85, 24, 77], ⟨247, true, (60001/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [57, 62, 22, 82, 11, 75, 74], ⟨347, true, (54403/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [58, 63, 23, 83, 3, 52], ⟨137, false, (573599/1000000)⟩⟩]
def state47 : List Endpoint := [⟨137, false, (573599/1000000)⟩, ⟨347, true, (54403/250000)⟩, ⟨247, true, (60001/250000)⟩, ⟨568, true, (165687/1000000)⟩, ⟨13, true, (93643/250000)⟩, ⟨123, true, (21639/62500)⟩, ⟨158, true, (77347/200000)⟩, ⟨139, true, (183003/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 64, 24, 84, 12, 66, 44], ⟨478, true, (151187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [60, 65, 25, 85, 33, 7], ⟨578, true, (125437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 5, 84, 42, 91, 11, 83], ⟨236, true, (32981/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [60, 65, 17, 87, 20, 38, 18], ⟨467, true, (138927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 40, 83, 1, 91, 89, 30], ⟨56, true, (241113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 41, 84, 2, 42, 39, 28], ⟨67, true, (183873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 42, 85, 3, 56, 57, 73], ⟨567, true, (106149/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 78, 25, 4, 37, 82, 6], ⟨468, true, (137707/1000000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (137707/1000000)⟩, ⟨567, true, (106149/1000000)⟩, ⟨67, true, (183873/1000000)⟩, ⟨56, true, (241113/1000000)⟩, ⟨467, true, (138927/1000000)⟩, ⟨236, true, (32981/250000)⟩, ⟨578, true, (125437/1000000)⟩, ⟨478, true, (151187/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨468, true, (137707/1000000)⟩, ⟨567, true, (106149/1000000)⟩, ⟨67, true, (183873/1000000)⟩, ⟨56, true, (241113/1000000)⟩, ⟨467, true, (138927/1000000)⟩, ⟨236, true, (32981/250000)⟩, ⟨578, true, (125437/1000000)⟩, ⟨137, false, (573599/1000000)⟩, ⟨347, true, (54403/250000)⟩, ⟨247, true, (60001/250000)⟩, ⟨568, true, (165687/1000000)⟩, ⟨13, true, (93643/250000)⟩, ⟨123, true, (21639/62500)⟩, ⟨139, true, (183003/500000)⟩, ⟨137, true, (347037/1000000)⟩, ⟨59, true, (324793/1000000)⟩, ⟨15, true, (93643/250000)⟩, ⟨34, true, (92093/250000)⟩, ⟨178, true, (168301/1000000)⟩, ⟨69, true, (260707/1000000)⟩, ⟨167, true, (161037/1000000)⟩, ⟨358, true, (5687/50000)⟩, ⟨37, true, (101609/250000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨37, false, (1799/2500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (44191/250000)⟩, ⟨145, false, (29336385633/62500000000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨235, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 24, 28, 30, 36, 42, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [31, 41, 14, 29, 11, 16], ⟨17, true, (188607/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 21, 49, 50, 12, 23], ⟨36, true, (31657/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 22, 50, 51, 55, 10], ⟨346, true, (121313/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 23, 51, 52, 57, 48, 47], ⟨456, true, (132447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 45, 46, 48, 21, 66, 15], ⟨37, true, (406629/1000000)⟩⟩, ⟨.polynomial 0, [3, 24, 52], ⟨39, true, (96067/200000)⟩⟩, ⟨.polynomial 42, [67, 5, 47], ⟨15, true, (374607/1000000)⟩⟩, ⟨.polynomial 43, [10, 66, 17], ⟨58, true, (2499/5000)⟩⟩]
def state49 : List Endpoint := [⟨58, true, (2499/5000)⟩, ⟨15, true, (374607/1000000)⟩, ⟨39, true, (96067/200000)⟩, ⟨37, true, (406629/1000000)⟩, ⟨456, true, (132447/1000000)⟩, ⟨346, true, (121313/1000000)⟩, ⟨36, true, (31657/250000)⟩, ⟨17, true, (188607/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 44, [13, 64, 5], ⟨234, true, (346237/1000000)⟩⟩, ⟨.polynomial 45, [65, 64, 9], ⟨248, true, (323707/1000000)⟩⟩, ⟨.polynomial 60, [51, 16, 28], ⟨158, true, (193369/500000)⟩⟩, ⟨.polynomial 47, [12, 50, 48], ⟨569, true, (292149/1000000)⟩⟩, ⟨.polynomial 61, [23, 60, 7, 61, 19], ⟨36, true, (126659/1000000)⟩⟩, ⟨.polynomial 49, [25, 34, 71, 63, 46], ⟨138, true, (69257/500000)⟩⟩, ⟨.polynomial 50, [68, 0, 66, 64, 42], ⟨358, true, (113741/1000000)⟩⟩, ⟨.polynomial 51, [6, 60, 72, 69, 43], ⟨245, true, (56763/250000)⟩⟩]
def state50 : List Endpoint := [⟨245, true, (56763/250000)⟩, ⟨358, true, (113741/1000000)⟩, ⟨138, true, (69257/500000)⟩, ⟨36, true, (126659/1000000)⟩, ⟨569, true, (292149/1000000)⟩, ⟨158, true, (193369/500000)⟩, ⟨248, true, (323707/1000000)⟩, ⟨234, true, (346237/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [77, 5, 8, 57, 52], ⟨578, true, (125441/1000000)⟩⟩, ⟨.polynomial 54, [28, 58, 10, 31, 48], ⟨17, true, (188621/1000000)⟩⟩, ⟨.polynomial 67, [71, 58, 31, 63, 49], ⟨149, true, (173317/1000000)⟩⟩, ⟨.polynomial 12, [68, 28, 67, 76, 33, 75, 53], ⟨167, true, (2013/12500)⟩⟩, ⟨.polynomial 63, [23, 33, 8, 31, 35, 69, 51], ⟨69, true, (130383/500000)⟩⟩, ⟨.polynomial 57, [5, 70, 17, 33, 77, 71, 49], ⟨256, true, (36481/200000)⟩⟩, ⟨.polynomial 65, [78, 36, 26, 34, 31, 71, 50], ⟨267, true, (142433/1000000)⟩⟩, ⟨.polynomial 66, [87, 70, 79, 17, 49, 74, 55], ⟨46, true, (120503/1000000)⟩⟩]
def state51 : List Endpoint := [⟨46, true, (120503/1000000)⟩, ⟨267, true, (142433/1000000)⟩, ⟨256, true, (36481/200000)⟩, ⟨69, true, (130383/500000)⟩, ⟨167, true, (2013/12500)⟩, ⟨149, true, (173317/1000000)⟩, ⟨17, true, (188621/1000000)⟩, ⟨578, true, (125441/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [11, 0, 21], ⟨34, true, (14739/40000)⟩⟩, ⟨.polynomial 24, [1, 84, 25], ⟨48, true, (35121/100000)⟩⟩, ⟨.polynomial 25, [87, 8, 67], ⟨15, true, (374621/1000000)⟩⟩, ⟨.polynomial 29, [32, 5, 51], ⟨235, true, (459677/1000000)⟩⟩, ⟨.polynomial 33, [77, 76, 8], ⟨137, true, (2169/6250)⟩⟩, ⟨.polynomial 37, [20], ⟨123, true, (346237/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨13, true, (374621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 79, 33, 18, 23, 16, 14], ⟨568, true, (82847/500000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (82847/500000)⟩, ⟨13, true, (374621/1000000)⟩, ⟨123, true, (346237/1000000)⟩, ⟨137, true, (2169/6250)⟩, ⟨235, true, (459677/1000000)⟩, ⟨15, true, (374621/1000000)⟩, ⟨48, true, (35121/100000)⟩, ⟨34, true, (14739/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨568, true, (82847/500000)⟩, ⟨13, true, (374621/1000000)⟩, ⟨123, true, (346237/1000000)⟩, ⟨137, true, (2169/6250)⟩, ⟨235, true, (459677/1000000)⟩, ⟨15, true, (374621/1000000)⟩, ⟨48, true, (35121/100000)⟩, ⟨34, true, (14739/40000)⟩, ⟨267, true, (142433/1000000)⟩, ⟨69, true, (130383/500000)⟩, ⟨167, true, (2013/12500)⟩, ⟨149, true, (173317/1000000)⟩, ⟨17, true, (188621/1000000)⟩, ⟨245, true, (56763/250000)⟩, ⟨569, true, (292149/1000000)⟩, ⟨248, true, (323707/1000000)⟩, ⟨37, true, (406629/1000000)⟩, ⟨56, true, (241113/1000000)⟩, ⟨148, true, (12303/50000)⟩, ⟨356, true, (36337/250000)⟩, ⟨237, false, (81451/125000)⟩, ⟨26, true, (103471/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (44191/250000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨239, false, (750259/1000000)⟩, ⟨234, false, (323173313991/500000000000)⟩, ⟨58, false, (54753/62500)⟩, ⟨15, false, (657264580793/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (285479904939/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33163614367/62500000000)⟩, ⟨345, true, (126093/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (33261668551/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (277630319317/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (170098423/976562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 20, 22, 27, 35, 55, 56, 57, 58, 60, 61, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [28, 32, 12, 52, 55, 13, 48], ⟨247, true, (240009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [29, 33, 13, 53, 8, 46, 45], ⟨347, true, (217627/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [30, 34, 14, 54, 3, 26], ⟨137, false, (71699/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [31, 35, 15, 55, 9, 37, 21], ⟨478, true, (18899/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [31, 4, 54, 21, 60, 8, 53], ⟨236, true, (5277/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [25, 44, 13, 0, 20, 48, 1], ⟨468, true, (34427/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [30, 38, 9, 29, 7, 11], ⟨17, true, (188633/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 17, 46, 47, 8, 23], ⟨36, true, (31667/250000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (31667/250000)⟩, ⟨17, true, (188633/1000000)⟩, ⟨468, true, (34427/250000)⟩, ⟨236, true, (5277/40000)⟩, ⟨478, true, (18899/125000)⟩, ⟨137, false, (71699/125000)⟩, ⟨347, true, (217627/1000000)⟩, ⟨247, true, (240009/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 18, 47, 48, 52, 6], ⟨346, true, (121317/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 19, 48, 49, 54, 45, 44], ⟨456, true, (4139/31250)⟩⟩, ⟨.polynomial 0, [2, 19, 48], ⟨39, true, (240217/500000)⟩⟩, ⟨.polynomial 42, [63, 4, 43], ⟨15, true, (374633/1000000)⟩⟩, ⟨.polynomial 44, [7, 59, 3], ⟨234, true, (173121/500000)⟩⟩, ⟨.polynomial 45, [60, 59, 7], ⟨248, true, (80927/250000)⟩⟩, ⟨.polynomial 51, [1, 50, 62, 59, 36], ⟨245, true, (113527/500000)⟩⟩, ⟨.polynomial 54, [16, 47, 3, 18, 39], ⟨17, true, (94319/500000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (94319/500000)⟩, ⟨245, true, (113527/500000)⟩, ⟨248, true, (80927/250000)⟩, ⟨234, true, (173121/500000)⟩, ⟨15, true, (374633/1000000)⟩, ⟨39, true, (240217/500000)⟩, ⟨456, true, (4139/31250)⟩, ⟨346, true, (121317/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 12, [56, 15, 55, 64, 19, 63, 42], ⟨167, true, (161041/1000000)⟩⟩, ⟨.polynomial 57, [2, 57, 7, 19, 64, 58, 39], ⟨256, true, (22801/125000)⟩⟩, ⟨.polynomial 66, [73, 56, 65, 7, 39, 60, 43], ⟨46, true, (24103/200000)⟩⟩, ⟨.polynomial 23, [72, 48, 7, 56, 20, 49, 43], ⟨79, true, (17353/125000)⟩⟩, ⟨.polynomial 24, [1, 70, 14], ⟨48, true, (351223/1000000)⟩⟩, ⟨.polynomial 25, [73, 5, 53], ⟨15, true, (187319/500000)⟩⟩, ⟨.polynomial 27, [74, 2, 52], ⟨59, true, (40603/125000)⟩⟩, ⟨.polynomial 29, [18, 5, 42], ⟨235, true, (459681/1000000)⟩⟩]
def state55 : List Endpoint := [⟨235, true, (459681/1000000)⟩, ⟨59, true, (40603/125000)⟩, ⟨15, true, (187319/500000)⟩, ⟨48, true, (351223/1000000)⟩, ⟨79, true, (17353/125000)⟩, ⟨46, true, (24103/200000)⟩, ⟨256, true, (22801/125000)⟩, ⟨167, true, (161041/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨235, true, (459681/1000000)⟩, ⟨59, true, (40603/125000)⟩, ⟨15, true, (187319/500000)⟩, ⟨48, true, (351223/1000000)⟩, ⟨167, true, (161041/1000000)⟩, ⟨248, true, (80927/250000)⟩, ⟨149, true, (173317/1000000)⟩, ⟨569, true, (292149/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (44191/250000)⟩, ⟨135, false, (873907/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 7, 10, 35, 38, 46, 47, 48, 54, 55, 56, 57, 62, 63, 64, 65, 67, 71, 73, 74, 75, 76, 78, 80] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 33, [17, 16, 4], ⟨137, true, (347041/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨13, true, (187319/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 15, 1, 11, 0, 4], ⟨17, true, (94321/500000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (94321/500000)⟩, ⟨13, true, (187319/500000)⟩, ⟨137, true, (347041/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-187319/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-40603/125000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-459681/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-80927/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-173317/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-292149/1000000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-94321/500000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-351223/1000000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (187319/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((187319/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (40603/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((40603/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (459681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((459681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (80927/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((80927/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (173317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((173317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (292149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((292149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (94321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((94321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (351223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((351223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((6233/50000),(11117/25000)), ((123887/1000000),(16409/40000)), ((36473/62500),(869851/1000000)), ((531009/1000000),(419613/500000)), ((553151/1000000),(869851/1000000)), ((138831/250000),(87533/100000)), ((46193/100000),(347813/500000)), ((10883/50000),(441957/1000000)), ((251293/1000000),(25591/40000)), ((632741/1000000),(875339/1000000)), ((756193/1000000),1), ((124661/1000000),(14687/31250)), ((123887/1000000),(496519/1000000)), ((18139/25000),1)]

def box0 : Box := [((7747/62500),(223679/500000)), ((1932/15625),(207113/500000)), ((583329/1000000),(873907/1000000)), ((8284/15625),(105157/125000)), ((536773/1000000),(873907/1000000)), ((110529/200000),(876051/1000000)), ((113073/250000),(700543/1000000)), ((27119/125000),(461267/1000000)), ((114399/500000),(322063/500000)), ((624421/1000000),(54753/62500)), ((75123/100000),1), ((7747/62500),(492117/1000000)), ((1932/15625),(125781/250000)), ((706071/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(223679/500000)⟩, ⟨0,5,true,(110529/200000)⟩, ⟨1,12,false,(125781/250000)⟩, ⟨2,1,false,(207113/500000)⟩, ⟨2,2,true,(583329/1000000)⟩, ⟨3,11,false,(492117/1000000)⟩, ⟨4,10,true,(75123/100000)⟩, ⟨5,3,false,(105157/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((7747/62500),(223679/500000)), ((1932/15625),(207113/500000)), ((583329/1000000),(873907/1000000)), ((8284/15625),(105157/125000)), ((34273/62500),(873907/1000000)), ((110529/200000),(876051/1000000)), ((460199/1000000),(700543/1000000)), ((27119/125000),(461267/1000000)), ((12541/50000),(6441/10000)), ((157793/250000),(54753/62500)), ((75123/100000),1), ((7747/62500),(492117/1000000)), ((1932/15625),(100163/200000)), ((722359/1000000),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(34273/62500)⟩, ⟨7,13,true,(714657/1000000)⟩, ⟨8,13,true,(722359/1000000)⟩, ⟨9,12,false,(100163/200000)⟩, ⟨10,8,true,(12541/50000)⟩, ⟨11,9,true,(157793/250000)⟩, ⟨12,8,false,(6441/10000)⟩, ⟨13,6,true,(460199/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((7747/62500),(223679/500000)), ((15469/125000),(207113/500000)), ((583329/1000000),(217587/250000)), ((8293/15625),(105157/125000)), ((34273/62500),(217587/250000)), ((110529/200000),(218863/250000)), ((460199/1000000),(174991/250000)), ((27119/125000),(44767/100000)), ((12541/50000),(6441/10000)), ((157793/250000),(54753/62500)), ((75123/100000),1), ((7747/62500),(492117/1000000)), ((15469/125000),(100163/200000)), ((722359/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(44767/100000)⟩, ⟨14,6,false,(174991/250000)⟩, ⟨15,2,false,(217587/250000)⟩, ⟨16,4,false,(217587/250000)⟩, ⟨17,5,false,(218863/250000)⟩, ⟨18,12,true,(15469/125000)⟩, ⟨19,1,true,(15469/125000)⟩, ⟨20,3,true,(8293/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24913/200000),(222503/500000)), ((123853/1000000),(207113/500000)), ((583329/1000000),(217587/250000)), ((8293/15625),(105157/125000)), ((34273/62500),(217587/250000)), ((555011/1000000),(218863/250000)), ((460199/1000000),(174991/250000)), ((27119/125000),(44767/100000)), ((12541/50000),(6441/10000)), ((157793/250000),(54753/62500)), ((75123/100000),1), ((62291/500000),(490033/1000000)), ((123853/1000000),(249653/500000)), ((722359/1000000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(24913/200000)⟩, ⟨22,1,true,(123853/1000000)⟩, ⟨0,0,false,(222503/500000)⟩, ⟨0,5,true,(555011/1000000)⟩, ⟨23,11,false,(490033/1000000)⟩, ⟨1,12,false,(249653/500000)⟩, ⟨24,12,true,(123853/1000000)⟩, ⟨25,11,true,(62291/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24913/200000),(222503/500000)), ((123853/1000000),(410667/1000000)), ((291767/500000),(435117/500000)), ((8293/15625),(419733/500000)), ((552701/1000000),(217587/250000)), ((555011/1000000),(437709/500000)), ((460199/1000000),(174991/250000)), ((27119/125000),(44767/100000)), ((12541/50000),(6441/10000)), ((157793/250000),(54753/62500)), ((755757/1000000),1), ((62291/500000),(471789/1000000)), ((123853/1000000),(249653/500000)), ((722359/1000000),1)]
def cutGroup4 : List Cut := [⟨2,1,false,(410667/1000000)⟩, ⟨2,2,true,(291767/500000)⟩, ⟨3,11,false,(471789/1000000)⟩, ⟨4,2,false,(435117/500000)⟩, ⟨4,10,true,(755757/1000000)⟩, ⟨5,3,false,(419733/500000)⟩, ⟨6,4,true,(552701/1000000)⟩, ⟨8,5,false,(437709/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24913/200000),(222503/500000)), ((123853/1000000),(410667/1000000)), ((291767/500000),(435117/500000)), ((8293/15625),(419733/500000)), ((552701/1000000),(217587/250000)), ((555011/1000000),(437709/500000)), ((115429/250000),(174991/250000)), ((54393/250000),(44767/100000)), ((62809/250000),(320129/500000)), ((126477/200000),(437709/500000)), ((755757/1000000),1), ((62291/500000),(471789/1000000)), ((123853/1000000),(62157/125000)), ((181297/250000),1)]
def cutGroup5 : List Cut := [⟨8,13,true,(181297/250000)⟩, ⟨9,12,false,(62157/125000)⟩, ⟨26,9,false,(437709/500000)⟩, ⟨10,8,true,(62809/250000)⟩, ⟨11,9,true,(126477/200000)⟩, ⟨12,8,false,(320129/500000)⟩, ⟨27,7,true,(54393/250000)⟩, ⟨13,6,true,(115429/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124601/1000000),(222503/500000)), ((123853/1000000),(410667/1000000)), ((291767/500000),(434953/500000)), ((8293/15625),(419733/500000)), ((552701/1000000),(434953/500000)), ((555011/1000000),(54709/62500)), ((115429/250000),(139217/200000)), ((54393/250000),(89169/200000)), ((62809/250000),(320129/500000)), ((126477/200000),(437709/500000)), ((755757/1000000),1), ((124601/1000000),(471789/1000000)), ((123853/1000000),(62157/125000)), ((181297/250000),1)]
def cutGroup6 : List Cut := [⟨13,7,false,(89169/200000)⟩, ⟨14,6,false,(139217/200000)⟩, ⟨28,4,false,(435117/500000)⟩, ⟨29,0,true,(124601/1000000)⟩, ⟨30,11,true,(124601/1000000)⟩, ⟨15,2,false,(434953/500000)⟩, ⟨16,4,false,(434953/500000)⟩, ⟨17,5,false,(54709/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6233/50000),(11117/25000)), ((123887/1000000),(410667/1000000)), ((291767/500000),(434953/500000)), ((265493/500000),(419733/500000)), ((552701/1000000),(434953/500000)), ((138831/250000),(54709/62500)), ((115429/250000),(139217/200000)), ((54393/250000),(89169/200000)), ((62809/250000),(320129/500000)), ((126477/200000),(437709/500000)), ((755757/1000000),1), ((124601/1000000),(471789/1000000)), ((123887/1000000),(62157/125000)), ((181297/250000),1)]
def cutGroup7 : List Cut := [⟨18,12,true,(123877/1000000)⟩, ⟨19,1,true,(123877/1000000)⟩, ⟨20,3,true,(265493/500000)⟩, ⟨21,0,true,(6233/50000)⟩, ⟨22,1,true,(123887/1000000)⟩, ⟨0,0,false,(11117/25000)⟩, ⟨0,5,true,(138831/250000)⟩, ⟨24,12,true,(123887/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((6233/50000),(11117/25000)), ((123887/1000000),(16409/40000)), ((36473/62500),(173979/200000)), ((265493/500000),(419613/500000)), ((553151/1000000),(434953/500000)), ((138831/250000),(54709/62500)), ((115429/250000),(139217/200000)), ((54393/250000),(89169/200000)), ((62809/250000),(320129/500000)), ((126477/200000),(437709/500000)), ((756193/1000000),1), ((124661/1000000),(14687/31250)), ((123887/1000000),(62157/125000)), ((181297/250000),1)]
def cutGroup8 : List Cut := [⟨25,11,true,(124661/1000000)⟩, ⟨2,1,false,(16409/40000)⟩, ⟨2,2,true,(36473/62500)⟩, ⟨3,11,false,(14687/31250)⟩, ⟨4,2,false,(173979/200000)⟩, ⟨4,10,true,(756193/1000000)⟩, ⟨5,3,false,(419613/500000)⟩, ⟨6,4,true,(553151/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((6233/50000),(11117/25000)), ((123887/1000000),(16409/40000)), ((36473/62500),(173979/200000)), ((265493/500000),(419613/500000)), ((553151/1000000),(434953/500000)), ((138831/250000),(54709/62500)), ((46193/100000),(139217/200000)), ((10883/50000),(89169/200000)), ((251293/1000000),(25591/40000)), ((632741/1000000),(875339/1000000)), ((756193/1000000),1), ((124661/1000000),(14687/31250)), ((123887/1000000),(496519/1000000)), ((18139/25000),1)]
def cutGroup9 : List Cut := [⟨8,13,true,(18139/25000)⟩, ⟨9,12,false,(496519/1000000)⟩, ⟨26,9,false,(875339/1000000)⟩, ⟨10,8,true,(251293/1000000)⟩, ⟨11,9,true,(632741/1000000)⟩, ⟨12,8,false,(25591/40000)⟩, ⟨27,7,true,(10883/50000)⟩, ⟨13,6,true,(46193/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨13,7,false,(441957/1000000)⟩, ⟨14,6,false,(347813/500000)⟩, ⟨28,4,false,(173979/200000)⟩, ⟨15,2,false,(869851/1000000)⟩, ⟨16,4,false,(869851/1000000)⟩, ⟨17,5,false,(87533/100000)⟩, ⟨20,3,true,(531009/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  exact coordinate_bounds p hbox hs hstate56


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmmm
