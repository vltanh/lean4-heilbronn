module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppm

/-! The scalar contradiction of the BC/SH route Rpmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmmp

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((7377121/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((82631241/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((92092724946853/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((12107/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((205973251101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((130551073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb20 := (Bracket.fact (2,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨169, false, (371374867742899/690250000000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((371374867742899/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (71380169/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((71380169/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,1,6⟩
def clause : Clause := [[(-1,[29, 169]), (-1,[19, 269]), (1,[69, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(-1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (6,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 4 5 9 1 true (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (6,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 58, 56], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [11, 56, 38], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [85, 56, 84, 59, 12], ⟨29, true, (29603/250000)⟩⟩, ⟨.polynomial 3, [62, 56, 61, 58, 1], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 4, [83, 50, 81, 51, 27], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 5, [69, 54, 66, 55, 20], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 6, [56, 46, 55, 47, 13], ⟨148, true, (110913/1000000)⟩⟩, ⟨.polynomial 7, [58, 38, 54, 46, 10], ⟨359, true, (13497/125000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (13497/125000)⟩, ⟨148, true, (110913/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨29, true, (29603/250000)⟩, ⟨247, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 44, 77, 67, 16], ⟨14, true, (177819/500000)⟩⟩, ⟨.polynomial 9, [79, 40, 78, 41, 28], ⟨189, true, (28669/200000)⟩⟩, ⟨.polynomial 10, [69, 41, 64, 51, 19], ⟨149, true, (118917/1000000)⟩⟩, ⟨.polynomial 11, [70, 40, 7, 48, 10], ⟨127, true, (26937/250000)⟩⟩, ⟨.polynomial 12, [9, 1, 81, 69, 20], ⟨49, true, (10101/62500)⟩⟩, ⟨.polynomial 13, [10, 41, 82, 65, 21], ⟨69, true, (20741/200000)⟩⟩, ⟨.polynomial 14, [73, 80, 3, 94, 71, 85, 22], ⟨47, true, (178541/1000000)⟩⟩, ⟨.polynomial 15, [62, 81, 46, 91, 7, 86, 19], ⟨57, true, (30887/250000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (30887/250000)⟩, ⟨47, true, (178541/1000000)⟩, ⟨69, true, (20741/200000)⟩, ⟨49, true, (10101/62500)⟩, ⟨127, true, (26937/250000)⟩, ⟨149, true, (118917/1000000)⟩, ⟨189, true, (28669/200000)⟩, ⟨14, true, (177819/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 83, 54, 91, 62, 89, 34], ⟨346, true, (122941/1000000)⟩⟩, ⟨.polynomial 17, [63, 82, 45, 92, 61, 84, 35], ⟨369, true, (6461/62500)⟩⟩, ⟨.polynomial 18, [56, 84, 47, 5, 55, 4, 35], ⟨467, true, (73/625)⟩⟩, ⟨.polynomial 19, [93, 13, 86, 69, 92, 65, 42], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 20, [87, 64, 85, 66, 6, 14, 43], ⟨689, true, (94491/1000000)⟩⟩, ⟨.polynomial 21, [79, 65, 73, 71, 78, 67, 34], ⟨469, true, (28053/200000)⟩⟩, ⟨.polynomial 22, [105, 50, 13, 74, 104, 0, 32], ⟨69, true, (141427/1000000)⟩⟩, ⟨.polynomial 23, [106, 50, 82, 89, 105, 58, 44], ⟨279, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (131659/1000000)⟩, ⟨69, true, (141427/1000000)⟩, ⟨469, true, (28053/200000)⟩, ⟨689, true, (94491/1000000)⟩, ⟨468, true, (14397/125000)⟩, ⟨467, true, (73/625)⟩, ⟨369, true, (6461/62500)⟩, ⟨346, true, (122941/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 51, 71, 90, 102, 54, 43], ⟨379, true, (188587/1000000)⟩⟩, ⟨.polynomial 25, [85, 52, 66, 1, 84, 55, 34], ⟨479, true, (14471/125000)⟩⟩, ⟨.polynomial 26, [103, 100, 9], ⟨34, true, (308941/1000000)⟩⟩, ⟨.polynomial 27, [12, 98, 64], ⟨14, true, (364541/1000000)⟩⟩, ⟨.polynomial 28, [102, 95, 8], ⟨48, true, (37647/125000)⟩⟩, ⟨.polynomial 29, [13, 100, 62], ⟨15, true, (77387/250000)⟩⟩, ⟨.polynomial 30, [97, 7, 9], ⟨89, true, (164459/500000)⟩⟩, ⟨.polynomial 31, [94, 83, 13], ⟨239, true, (9043/31250)⟩⟩]
def state3 : List Endpoint := [⟨239, true, (9043/31250)⟩, ⟨89, true, (164459/500000)⟩, ⟨15, true, (77387/250000)⟩, ⟨48, true, (37647/125000)⟩, ⟨14, true, (364541/1000000)⟩, ⟨34, true, (308941/1000000)⟩, ⟨479, true, (14471/125000)⟩, ⟨379, true, (188587/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [42, 20, 69], ⟨247, false, (675747/1000000)⟩⟩, ⟨.polynomial 33, [91, 85, 11], ⟨249, true, (65253/200000)⟩⟩, ⟨.polynomial 34, [79, 9, 61], ⟨139, true, (374587/1000000)⟩⟩, ⟨.polynomial 35, [72, 16, 64], ⟨146, true, (757/2500)⟩⟩, ⟨.polynomial 36, [105, 36], ⟨16, true, (16533/125000)⟩⟩, ⟨.polynomial 37, [65, 54], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 38, [10, 55], ⟨49, true, (105049/500000)⟩⟩, ⟨.polynomial 39, [9], ⟨13, true, (77387/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (77387/250000)⟩, ⟨49, true, (105049/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨16, true, (16533/125000)⟩, ⟨146, true, (757/2500)⟩, ⟨139, true, (374587/1000000)⟩, ⟨249, true, (65253/200000)⟩, ⟨247, false, (675747/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (77387/250000)⟩, ⟨49, true, (105049/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨16, true, (16533/125000)⟩, ⟨146, true, (757/2500)⟩, ⟨139, true, (374587/1000000)⟩, ⟨249, true, (65253/200000)⟩, ⟨247, false, (675747/1000000)⟩, ⟨239, true, (9043/31250)⟩, ⟨89, true, (164459/500000)⟩, ⟨48, true, (37647/125000)⟩, ⟨14, true, (364541/1000000)⟩, ⟨34, true, (308941/1000000)⟩, ⟨479, true, (14471/125000)⟩, ⟨379, true, (188587/1000000)⟩, ⟨279, true, (131659/1000000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨47, true, (178541/1000000)⟩, ⟨127, true, (26937/250000)⟩, ⟨149, true, (118917/1000000)⟩, ⟨189, true, (28669/200000)⟩, ⟨359, true, (13497/125000)⟩, ⟨148, true, (110913/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 23, 25, 28, 29, 30, 32, 33, 35, 36, 41, 42, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 98, 99, 100, 101, 102, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [46, 16, 79, 82, 73, 14, 13], ⟨679, true, (1329/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 24, 79, 83, 11, 65, 57], ⟨468, true, (128453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [46, 63, 5, 84, 3, 65, 21], ⟨469, true, (18863/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [47, 64, 6, 85, 12, 61, 23], ⟨689, true, (133337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [46, 58, 81, 21, 45, 43], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [46, 3, 79, 84, 47, 31], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,3, true⟩, [44, 54, 79, 83, 50, 49], ⟨37, false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [45, 55, 80, 84, 94, 76, 13], ⟨247, true, (23637/62500)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (23637/62500)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨689, true, (133337/1000000)⟩, ⟨469, true, (18863/125000)⟩, ⟨468, true, (128453/1000000)⟩, ⟨679, true, (1329/12500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [46, 56, 81, 85, 93, 32, 75], ⟨267, true, (23947/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [47, 57, 82, 86, 21, 74, 72], ⟨347, true, (35319/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [48, 58, 83, 87, 89, 14, 7], ⟨467, true, (150443/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [49, 59, 84, 88, 21, 33, 64], ⟨478, true, (70757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 59, 86, 87, 100, 84, 83], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [47, 74, 37, 0, 21, 18], ⟨369, true, (21687/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [47, 73, 5, 1, 20, 77, 27], ⟨469, true, (164967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 1, 82, 2, 101, 15, 91], ⟨16, true, (149191/1000000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (149191/1000000)⟩, ⟨469, true, (164967/1000000)⟩, ⟨369, true, (21687/200000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨478, true, (70757/500000)⟩, ⟨467, true, (150443/1000000)⟩, ⟨347, true, (35319/125000)⟩, ⟨267, true, (23947/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [48, 2, 83, 3, 100, 97, 89], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [48, 21, 41, 85, 46, 42], ⟨169, false, (3149/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [49, 72, 36, 10, 54, 52], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [26, 8, 10, 87, 88, 37], ⟨126, true, (28301/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [48, 74, 80, 10, 86, 47], ⟨357, false, (67739/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 75, 81, 11, 42, 76, 71], ⟨579, true, (94589/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [16, 71, 11, 76, 109, 108, 107], ⟨27, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [17, 72, 12, 77, 92, 3], ⟨127, true, (7109/62500)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (7109/62500)⟩, ⟨27, true, (119209/1000000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨126, true, (28301/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨169, false, (3149/6250)⟩, ⟨67, true, (28993/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨127, true, (7109/62500)⟩, ⟨27, true, (119209/1000000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨126, true, (28301/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨169, false, (3149/6250)⟩, ⟨67, true, (28993/250000)⟩, ⟨16, true, (149191/1000000)⟩, ⟨469, true, (164967/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨478, true, (70757/500000)⟩, ⟨467, true, (150443/1000000)⟩, ⟨347, true, (35319/125000)⟩, ⟨267, true, (23947/250000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨689, true, (133337/1000000)⟩, ⟨468, true, (128453/1000000)⟩, ⟨679, true, (1329/12500)⟩, ⟨69, true, (80399/500000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨48, true, (37647/125000)⟩, ⟨14, true, (364541/1000000)⟩, ⟨479, true, (14471/125000)⟩, ⟨279, true, (131659/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 26, 29, 34, 35, 37, 39, 49, 50, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 94, 95, 97, 98, 100, 101, 103, 104, 106, 107, 109, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [23, 38], ⟨148, true, (139129/1000000)⟩⟩, ⟨.polynomial 41, [25, 38], ⟨49, true, (42773/200000)⟩⟩, ⟨.polynomial 42, [16, 48], ⟨124, true, (347819/500000)⟩⟩, ⟨.polynomial 43, [74, 11, 60], ⟨13, true, (335191/1000000)⟩⟩, ⟨.polynomial 44, [75, 11, 59], ⟨37, true, (75493/250000)⟩⟩, ⟨.polynomial 45, [74, 71, 24], ⟨48, true, (314453/1000000)⟩⟩, ⟨.polynomial 46, [13, 72, 50], ⟨78, true, (75493/250000)⟩⟩, ⟨.polynomial 47, [73, 28, 25], ⟨89, true, (77427/200000)⟩⟩]
def state8 : List Endpoint := [⟨89, true, (77427/200000)⟩, ⟨78, true, (75493/250000)⟩, ⟨48, true, (314453/1000000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (335191/1000000)⟩, ⟨124, true, (347819/500000)⟩, ⟨49, true, (42773/200000)⟩, ⟨148, true, (139129/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [18, 12, 65], ⟨123, true, (325413/1000000)⟩⟩, ⟨.polynomial 49, [19, 23, 64], ⟨237, true, (307997/1000000)⟩⟩, ⟨.polynomial 1, [41, 10, 61], ⟨247, false, (669751/1000000)⟩⟩, ⟨.polynomial 50, [73, 72, 20], ⟨249, true, (350967/1000000)⟩⟩, ⟨.polynomial 51, [12, 38, 57], ⟨129, true, (338403/1000000)⟩⟩, ⟨.polynomial 52, [26, 69, 64], ⟨134, true, (58569/125000)⟩⟩, ⟨.polynomial 53, [65, 26, 60], ⟨146, true, (336443/1000000)⟩⟩, ⟨.polynomial 54, [61, 60, 35], ⟨169, true, (1827/6250)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (1827/6250)⟩, ⟨146, true, (336443/1000000)⟩, ⟨134, true, (58569/125000)⟩, ⟨129, true, (338403/1000000)⟩, ⟨249, true, (350967/1000000)⟩, ⟨247, false, (669751/1000000)⟩, ⟨237, true, (307997/1000000)⟩, ⟨123, true, (325413/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [13, 30, 78, 16, 5], ⟨126, true, (28821/250000)⟩⟩, ⟨.polynomial 5, [8, 77, 81, 3, 52], ⟨138, true, (55939/500000)⟩⟩, ⟨.polynomial 10, [15, 65, 5, 71, 48], ⟨149, true, (15989/125000)⟩⟩, ⟨.polynomial 11, [16, 65, 2, 70, 35], ⟨127, true, (28567/250000)⟩⟩, ⟨.polynomial 55, [8, 67, 7, 72, 47], ⟨259, true, (120757/1000000)⟩⟩, ⟨.polynomial 16, [7, 87, 6, 91, 78, 15, 59], ⟨346, true, (6913/50000)⟩⟩, ⟨.polynomial 17, [79, 14, 6, 92, 44, 88, 60], ⟨369, true, (65091/500000)⟩⟩, ⟨.polynomial 18, [8, 88, 69, 21, 74, 44, 60], ⟨467, true, (38147/250000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (38147/250000)⟩, ⟨369, true, (65091/500000)⟩, ⟨346, true, (6913/50000)⟩, ⟨259, true, (120757/1000000)⟩, ⟨127, true, (28567/250000)⟩, ⟨149, true, (15989/125000)⟩, ⟨138, true, (55939/500000)⟩, ⟨126, true, (28821/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [20, 85, 46, 97, 91, 34, 65], ⟨126, true, (118271/1000000)⟩⟩, ⟨.polynomial 20, [91, 47, 17, 82, 46, 7, 67], ⟨689, true, (2103/15625)⟩⟩, ⟨.polynomial 21, [88, 48, 87, 12, 14, 83, 59], ⟨469, true, (168263/1000000)⟩⟩, ⟨.polynomial 57, [20, 74, 19, 76, 92, 75, 66], ⟨789, true, (6589/50000)⟩⟩, ⟨.polynomial 23, [103, 73, 25, 93, 102, 53, 68], ⟨279, true, (134673/1000000)⟩⟩, ⟨.polynomial 24, [101, 74, 87, 94, 25, 31, 68], ⟨379, true, (3083/15625)⟩⟩, ⟨.polynomial 25, [93, 75, 83, 1, 27, 32, 60], ⟨479, true, (58863/500000)⟩⟩, ⟨.polynomial 26, [102, 100, 9], ⟨34, true, (16213/50000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (16213/50000)⟩, ⟨479, true, (58863/500000)⟩, ⟨379, true, (3083/15625)⟩, ⟨279, true, (134673/1000000)⟩, ⟨789, true, (6589/50000)⟩, ⟨469, true, (168263/1000000)⟩, ⟨689, true, (2103/15625)⟩, ⟨126, true, (118271/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [98, 53, 6], ⟨89, true, (38839/100000)⟩⟩, ⟨.polynomial 33, [95, 94, 6], ⟨249, true, (354263/1000000)⟩⟩, ⟨.polynomial 34, [90, 4, 79], ⟨139, true, (23957/62500)⟩⟩, ⟨.polynomial 35, [86, 11, 81], ⟨146, true, (84647/250000)⟩⟩, ⟨.polynomial 37, [20, 73], ⟨69, true, (6739/40000)⟩⟩, ⟨.polynomial 58, [1, 43], ⟨469, true, (171829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [81, 16, 107, 109, 103, 8, 7], ⟨679, true, (53761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [54, 94, 46, 110, 33, 99, 50], ⟨468, true, (66723/500000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (66723/500000)⟩, ⟨679, true, (53761/500000)⟩, ⟨469, true, (171829/1000000)⟩, ⟨69, true, (6739/40000)⟩, ⟨146, true, (84647/250000)⟩, ⟨139, true, (23957/62500)⟩, ⟨249, true, (354263/1000000)⟩, ⟨89, true, (38839/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (66723/500000)⟩, ⟨679, true, (53761/500000)⟩, ⟨469, true, (171829/1000000)⟩, ⟨69, true, (6739/40000)⟩, ⟨146, true, (84647/250000)⟩, ⟨139, true, (23957/62500)⟩, ⟨249, true, (354263/1000000)⟩, ⟨89, true, (38839/100000)⟩, ⟨34, true, (16213/50000)⟩, ⟨479, true, (58863/500000)⟩, ⟨279, true, (134673/1000000)⟩, ⟨789, true, (6589/50000)⟩, ⟨126, true, (118271/1000000)⟩, ⟨369, true, (65091/500000)⟩, ⟨259, true, (120757/1000000)⟩, ⟨127, true, (28567/250000)⟩, ⟨149, true, (15989/125000)⟩, ⟨134, true, (58569/125000)⟩, ⟨237, true, (307997/1000000)⟩, ⟨48, true, (314453/1000000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (335191/1000000)⟩, ⟨124, true, (347819/500000)⟩, ⟨148, true, (139129/1000000)⟩, ⟨27, true, (119209/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨67, true, (28993/250000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 19, 20, 21, 26, 30, 34, 35, 36, 37, 39, 41, 43, 45, 47, 55, 57, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [28, 56, 27, 72, 7, 55, 11], ⟨689, true, (28613/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [40, 47, 67, 70, 77, 23, 7], ⟨247, true, (384551/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [41, 48, 68, 71, 76, 14, 64], ⟨267, true, (49211/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [42, 49, 69, 72, 11, 20, 63], ⟨347, true, (7313/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [43, 50, 70, 73, 74, 8, 6], ⟨467, true, (162613/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [44, 51, 71, 74, 24, 28, 56], ⟨478, true, (150417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [35, 51, 73, 33, 83, 24, 71], ⟨236, true, (24659/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,1, true⟩, [45, 6, 10, 74, 49, 38, 23], ⟨146, false, (659521/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, false, (659521/1000000)⟩, ⟨236, true, (24659/200000)⟩, ⟨478, true, (150417/1000000)⟩, ⟨467, true, (162613/1000000)⟩, ⟨347, true, (7313/25000)⟩, ⟨267, true, (49211/500000)⟩, ⟨247, true, (384551/1000000)⟩, ⟨689, true, (28613/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 66, 20, 1, 14, 68, 24], ⟨469, true, (175309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 22, 71, 2, 84, 30, 77], ⟨16, true, (19171/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [45, 23, 72, 3, 34, 30, 76], ⟨67, true, (6167/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [45, 15, 23, 74, 43, 41], ⟨169, false, (50331/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 64, 27, 10, 26, 65, 60], ⟨579, true, (19189/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 60, 8, 65, 89, 88, 87], ⟨27, true, (29807/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 61, 9, 66, 36, 26], ⟨127, true, (11477/100000)⟩⟩, ⟨.polynomial 40, [34, 55], ⟨148, true, (145263/1000000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (145263/1000000)⟩, ⟨127, true, (11477/100000)⟩, ⟨27, true, (29807/250000)⟩, ⟨579, true, (19189/200000)⟩, ⟨169, false, (50331/100000)⟩, ⟨67, true, (6167/50000)⟩, ⟨16, true, (19171/125000)⟩, ⟨469, true, (175309/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [13, 63], ⟨124, true, (21821/31250)⟩⟩, ⟨.polynomial 43, [89, 7, 75], ⟨13, true, (42421/125000)⟩⟩, ⟨.polynomial 44, [90, 7, 74], ⟨37, true, (15467/50000)⟩⟩, ⟨.polynomial 45, [89, 86, 19], ⟨48, true, (159723/500000)⟩⟩, ⟨.polynomial 46, [9, 87, 65], ⟨78, true, (15467/50000)⟩⟩, ⟨.polynomial 47, [88, 24, 20], ⟨89, true, (20227/50000)⟩⟩, ⟨.polynomial 49, [15, 19, 78], ⟨237, true, (314717/1000000)⟩⟩, ⟨.polynomial 1, [57, 8, 75], ⟨247, false, (26749/40000)⟩⟩]
def state15 : List Endpoint := [⟨247, false, (26749/40000)⟩, ⟨237, true, (314717/1000000)⟩, ⟨89, true, (20227/50000)⟩, ⟨78, true, (15467/50000)⟩, ⟨48, true, (159723/500000)⟩, ⟨37, true, (15467/50000)⟩, ⟨13, true, (42421/125000)⟩, ⟨124, true, (21821/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [87, 86, 15], ⟨249, true, (361309/1000000)⟩⟩, ⟨.polynomial 51, [10, 35, 71], ⟨129, true, (342443/1000000)⟩⟩, ⟨.polynomial 52, [22, 83, 78], ⟨134, true, (11963/25000)⟩⟩, ⟨.polynomial 53, [79, 22, 74], ⟨146, true, (348613/1000000)⟩⟩, ⟨.polynomial 54, [75, 74, 29], ⟨169, true, (146761/500000)⟩⟩, ⟨.polynomial 3, [12, 26, 92, 14, 5], ⟨126, true, (118731/1000000)⟩⟩, ⟨.polynomial 10, [13, 78, 4, 84, 63], ⟨149, true, (64403/500000)⟩⟩, ⟨.polynomial 11, [14, 78, 1, 83, 23], ⟨127, true, (57603/500000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (57603/500000)⟩, ⟨149, true, (64403/500000)⟩, ⟨126, true, (118731/1000000)⟩, ⟨169, true, (146761/500000)⟩, ⟨146, true, (348613/1000000)⟩, ⟨134, true, (11963/25000)⟩, ⟨129, true, (342443/1000000)⟩, ⟨249, true, (361309/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨127, true, (57603/500000)⟩, ⟨149, true, (64403/500000)⟩, ⟨169, true, (146761/500000)⟩, ⟨146, true, (348613/1000000)⟩, ⟨134, true, (11963/25000)⟩, ⟨129, true, (342443/1000000)⟩, ⟨249, true, (361309/1000000)⟩, ⟨237, true, (314717/1000000)⟩, ⟨89, true, (20227/50000)⟩, ⟨78, true, (15467/50000)⟩, ⟨48, true, (159723/500000)⟩, ⟨37, true, (15467/50000)⟩, ⟨13, true, (42421/125000)⟩, ⟨124, true, (21821/31250)⟩, ⟨148, true, (145263/1000000)⟩, ⟨27, true, (29807/250000)⟩, ⟨579, true, (19189/200000)⟩, ⟨169, false, (50331/100000)⟩, ⟨67, true, (6167/50000)⟩, ⟨236, true, (24659/200000)⟩, ⟨478, true, (150417/1000000)⟩, ⟨139, true, (23957/62500)⟩, ⟨479, true, (58863/500000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 25, 26, 37, 41, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [6, 45, 5, 50, 27], ⟨259, true, (30819/250000)⟩⟩, ⟨.polynomial 16, [5, 65, 4, 69, 56, 11, 38], ⟨346, true, (141611/1000000)⟩⟩, ⟨.polynomial 17, [57, 10, 4, 70, 23, 66, 39], ⟨369, true, (66779/500000)⟩⟩, ⟨.polynomial 56, [15, 62, 24, 74, 68, 22, 43], ⟨126, true, (121059/1000000)⟩⟩, ⟨.polynomial 57, [13, 49, 12, 51, 67, 50, 42], ⟨789, true, (13527/100000)⟩⟩, ⟨.polynomial 23, [78, 48, 18, 68, 77, 27, 44], ⟨279, true, (3381/25000)⟩⟩, ⟨.polynomial 24, [76, 49, 62, 69, 18, 22, 44], ⟨379, true, (12413/62500)⟩⟩, ⟨.polynomial 25, [68, 50, 58, 1, 20, 23, 37], ⟨479, true, (119247/1000000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (119247/1000000)⟩, ⟨379, true, (12413/62500)⟩, ⟨279, true, (3381/25000)⟩, ⟨789, true, (13527/100000)⟩, ⟨126, true, (121059/1000000)⟩, ⟨369, true, (66779/500000)⟩, ⟨346, true, (141611/1000000)⟩, ⟨259, true, (30819/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [77, 75, 6], ⟨34, true, (327611/1000000)⟩⟩, ⟨.polynomial 34, [63, 2, 52], ⟨139, true, (12019/31250)⟩⟩, ⟨.polynomial 37, [12, 46], ⟨69, true, (169167/1000000)⟩⟩, ⟨.polynomial 58, [14, 28], ⟨469, true, (177097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [53, 10, 79, 81, 75, 5, 4], ⟨679, true, (107839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [38, 66, 31, 82, 23, 71, 33], ⟨468, true, (16941/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [39, 67, 32, 83, 22, 66, 9], ⟨689, true, (146007/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [51, 58, 78, 81, 88, 28, 21], ⟨247, true, (96657/250000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (96657/250000)⟩, ⟨689, true, (146007/1000000)⟩, ⟨468, true, (16941/125000)⟩, ⟨679, true, (107839/1000000)⟩, ⟨469, true, (177097/1000000)⟩, ⟨69, true, (169167/1000000)⟩, ⟨139, true, (12019/31250)⟩, ⟨34, true, (327611/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [52, 59, 79, 82, 87, 12, 75], ⟨267, true, (4951/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [53, 60, 80, 83, 8, 21, 74], ⟨347, true, (147689/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [54, 61, 81, 84, 85, 21, 6], ⟨467, true, (82947/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [55, 62, 82, 85, 29, 33, 67], ⟨478, true, (30561/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [46, 62, 84, 38, 94, 27, 82], ⟨236, true, (62121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,1, true⟩, [56, 6, 10, 85, 60, 49, 22], ⟨146, false, (329713/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 77, 18, 1, 28, 79, 23], ⟨469, true, (22159/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 20, 82, 2, 95, 35, 88], ⟨16, true, (77059/500000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (77059/500000)⟩, ⟨469, true, (22159/125000)⟩, ⟨146, false, (329713/500000)⟩, ⟨236, true, (62121/500000)⟩, ⟨478, true, (30561/200000)⟩, ⟨467, true, (82947/500000)⟩, ⟨347, true, (147689/500000)⟩, ⟨267, true, (4951/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [56, 21, 83, 3, 39, 35, 87], ⟨67, true, (124371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 28, 21, 85, 54, 52], ⟨169, false, (50319/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 75, 26, 10, 25, 76, 71], ⟨579, true, (24053/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 71, 8, 76, 100, 99, 98], ⟨27, true, (119231/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 72, 9, 77, 41, 24], ⟨127, true, (115551/1000000)⟩⟩, ⟨.polynomial 40, [39, 66], ⟨148, true, (147569/1000000)⟩⟩, ⟨.polynomial 42, [13, 74], ⟨124, true, (69887/100000)⟩⟩, ⟨.polynomial 43, [100, 7, 86], ⟨13, true, (170059/500000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (170059/500000)⟩, ⟨124, true, (69887/100000)⟩, ⟨148, true, (147569/1000000)⟩, ⟨127, true, (115551/1000000)⟩, ⟨27, true, (119231/1000000)⟩, ⟨579, true, (24053/250000)⟩, ⟨169, false, (50319/100000)⟩, ⟨67, true, (124371/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨13, true, (170059/500000)⟩, ⟨124, true, (69887/100000)⟩, ⟨148, true, (147569/1000000)⟩, ⟨127, true, (115551/1000000)⟩, ⟨27, true, (119231/1000000)⟩, ⟨579, true, (24053/250000)⟩, ⟨169, false, (50319/100000)⟩, ⟨67, true, (124371/1000000)⟩, ⟨469, true, (22159/125000)⟩, ⟨146, false, (329713/500000)⟩, ⟨236, true, (62121/500000)⟩, ⟨478, true, (30561/200000)⟩, ⟨467, true, (82947/500000)⟩, ⟨347, true, (147689/500000)⟩, ⟨267, true, (4951/50000)⟩, ⟨689, true, (146007/1000000)⟩, ⟨468, true, (16941/125000)⟩, ⟨679, true, (107839/1000000)⟩, ⟨69, true, (169167/1000000)⟩, ⟨139, true, (12019/31250)⟩, ⟨479, true, (119247/1000000)⟩, ⟨279, true, (3381/25000)⟩, ⟨126, true, (121059/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 26, 28, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [68, 7, 52], ⟨37, true, (310371/1000000)⟩⟩, ⟨.polynomial 45, [67, 64, 17], ⟨48, true, (40191/125000)⟩⟩, ⟨.polynomial 46, [9, 65, 43], ⟨78, true, (310371/1000000)⟩⟩, ⟨.polynomial 47, [66, 21, 18], ⟨89, true, (204087/500000)⟩⟩, ⟨.polynomial 49, [14, 18, 56], ⟨237, true, (158131/500000)⟩⟩, ⟨.polynomial 50, [64, 63, 13], ⟨249, true, (45409/125000)⟩⟩, ⟨.polynomial 51, [9, 27, 48], ⟨129, true, (343791/1000000)⟩⟩, ⟨.polynomial 52, [20, 60, 55], ⟨134, true, (240689/500000)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (240689/500000)⟩, ⟨129, true, (343791/1000000)⟩, ⟨249, true, (45409/125000)⟩, ⟨237, true, (158131/500000)⟩, ⟨89, true, (204087/500000)⟩, ⟨78, true, (310371/1000000)⟩, ⟨48, true, (40191/125000)⟩, ⟨37, true, (310371/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [56, 20, 51], ⟨146, true, (175947/500000)⟩⟩, ⟨.polynomial 54, [52, 51, 26], ⟨169, true, (293839/1000000)⟩⟩, ⟨.polynomial 10, [11, 54, 3, 60, 40], ⟨149, true, (129073/1000000)⟩⟩, ⟨.polynomial 11, [12, 54, 33, 59, 20], ⟨127, true, (28909/250000)⟩⟩, ⟨.polynomial 55, [6, 56, 5, 61, 39], ⟨259, true, (7741/62500)⟩⟩, ⟨.polynomial 16, [5, 76, 4, 80, 67, 11, 49], ⟨346, true, (71313/500000)⟩⟩, ⟨.polynomial 17, [68, 10, 4, 81, 33, 77, 50], ⟨369, true, (67103/500000)⟩⟩, ⟨.polynomial 56, [15, 73, 34, 85, 79, 25, 54], ⟨126, true, (76/625)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (76/625)⟩, ⟨369, true, (67103/500000)⟩, ⟨346, true, (71313/500000)⟩, ⟨259, true, (7741/62500)⟩, ⟨127, true, (28909/250000)⟩, ⟨149, true, (129073/1000000)⟩, ⟨169, true, (293839/1000000)⟩, ⟨146, true, (175947/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [13, 60, 12, 62, 78, 61, 53], ⟨789, true, (16991/125000)⟩⟩, ⟨.polynomial 23, [89, 59, 18, 79, 88, 37, 55], ⟨279, true, (67751/500000)⟩⟩, ⟨.polynomial 24, [87, 60, 73, 80, 18, 23, 55], ⟨379, true, (39771/200000)⟩⟩, ⟨.polynomial 25, [79, 61, 69, 1, 20, 24, 49], ⟨479, true, (59789/500000)⟩⟩, ⟨.polynomial 26, [88, 86, 6], ⟨34, true, (164313/500000)⟩⟩, ⟨.polynomial 34, [74, 2, 63], ⟨139, true, (76971/200000)⟩⟩, ⟨.polynomial 37, [12, 57], ⟨69, true, (3387/20000)⟩⟩, ⟨.polynomial 58, [14, 29], ⟨469, true, (35761/200000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (35761/200000)⟩, ⟨69, true, (3387/20000)⟩, ⟨139, true, (76971/200000)⟩, ⟨34, true, (164313/500000)⟩, ⟨479, true, (59789/500000)⟩, ⟨379, true, (39771/200000)⟩, ⟨279, true, (67751/500000)⟩, ⟨789, true, (16991/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [64, 10, 90, 92, 86, 5, 4], ⟨679, true, (1686/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [50, 77, 32, 93, 23, 82, 36], ⟨468, true, (68099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [51, 78, 33, 94, 22, 77, 9], ⟨689, true, (2933/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [62, 69, 89, 92, 99, 28, 21], ⟨247, true, (193589/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [63, 70, 90, 93, 98, 12, 86], ⟨267, true, (1549/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [64, 71, 91, 94, 8, 21, 85], ⟨347, true, (296209/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [65, 72, 92, 95, 96, 21, 6], ⟨467, true, (33393/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [66, 73, 93, 96, 29, 33, 78], ⟨478, true, (76873/500000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (76873/500000)⟩, ⟨467, true, (33393/200000)⟩, ⟨347, true, (296209/1000000)⟩, ⟨267, true, (1549/15625)⟩, ⟨247, true, (193589/500000)⟩, ⟨689, true, (2933/20000)⟩, ⟨468, true, (68099/500000)⟩, ⟨679, true, (1686/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 73, 95, 39, 105, 27, 93], ⟨236, true, (6223/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,1, true⟩, [67, 6, 10, 96, 71, 61, 22], ⟨146, false, (329699/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 19, 92, 1, 105, 34, 98], ⟨16, true, (19283/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [67, 20, 93, 2, 39, 34, 97], ⟨67, true, (62261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [67, 27, 20, 95, 65, 63], ⟨169, false, (251583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 85, 25, 9, 24, 86, 81], ⟨579, true, (96273/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [4, 81, 7, 86, 110, 109, 108], ⟨27, true, (119233/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [5, 82, 8, 87, 40, 23], ⟨127, true, (115717/1000000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (115717/1000000)⟩, ⟨27, true, (119233/1000000)⟩, ⟨579, true, (96273/1000000)⟩, ⟨169, false, (251583/500000)⟩, ⟨67, true, (62261/500000)⟩, ⟨16, true, (19283/125000)⟩, ⟨146, false, (329699/500000)⟩, ⟨236, true, (6223/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨127, true, (115717/1000000)⟩, ⟨27, true, (119233/1000000)⟩, ⟨579, true, (96273/1000000)⟩, ⟨169, false, (251583/500000)⟩, ⟨67, true, (62261/500000)⟩, ⟨16, true, (19283/125000)⟩, ⟨146, false, (329699/500000)⟩, ⟨236, true, (6223/50000)⟩, ⟨478, true, (76873/500000)⟩, ⟨467, true, (33393/200000)⟩, ⟨347, true, (296209/1000000)⟩, ⟨267, true, (1549/15625)⟩, ⟨689, true, (2933/20000)⟩, ⟨468, true, (68099/500000)⟩, ⟨679, true, (1686/15625)⟩, ⟨469, true, (35761/200000)⟩, ⟨69, true, (3387/20000)⟩, ⟨139, true, (76971/200000)⟩, ⟨479, true, (59789/500000)⟩, ⟨279, true, (67751/500000)⟩, ⟨126, true, (76/625)⟩, ⟨48, true, (40191/125000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 24, 38, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 40, [21, 35], ⟨148, true, (148531/1000000)⟩⟩, ⟨.polynomial 42, [12, 43], ⟨124, true, (349493/500000)⟩⟩, ⟨.polynomial 43, [69, 7, 55], ⟨13, true, (42533/125000)⟩⟩, ⟨.polynomial 44, [70, 7, 54], ⟨37, true, (155261/500000)⟩⟩, ⟨.polynomial 45, [69, 66, 17], ⟨48, true, (161099/500000)⟩⟩, ⟨.polynomial 46, [9, 67, 45], ⟨78, true, (155261/500000)⟩⟩, ⟨.polynomial 47, [68, 22, 18], ⟨89, true, (409/1000)⟩⟩, ⟨.polynomial 49, [14, 18, 58], ⟨237, true, (79149/250000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (79149/250000)⟩, ⟨89, true, (409/1000)⟩, ⟨78, true, (155261/500000)⟩, ⟨48, true, (161099/500000)⟩, ⟨37, true, (155261/500000)⟩, ⟨13, true, (42533/125000)⟩, ⟨124, true, (349493/500000)⟩, ⟨148, true, (148531/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [66, 65, 23], ⟨249, true, (72961/200000)⟩⟩, ⟨.polynomial 51, [9, 28, 50], ⟨129, true, (344219/1000000)⟩⟩, ⟨.polynomial 52, [20, 62, 57], ⟨134, true, (482209/1000000)⟩⟩, ⟨.polynomial 53, [58, 20, 53], ⟨146, true, (70593/200000)⟩⟩, ⟨.polynomial 54, [54, 53, 26], ⟨169, true, (18369/62500)⟩⟩, ⟨.polynomial 10, [11, 56, 3, 62, 42], ⟨149, true, (129149/1000000)⟩⟩, ⟨.polynomial 11, [12, 56, 34, 61, 20], ⟨127, true, (115733/1000000)⟩⟩, ⟨.polynomial 55, [6, 58, 5, 63, 41], ⟨259, true, (621/5000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (621/5000)⟩, ⟨127, true, (115733/1000000)⟩, ⟨149, true, (129149/1000000)⟩, ⟨169, true, (18369/62500)⟩, ⟨146, true, (70593/200000)⟩, ⟨134, true, (482209/1000000)⟩, ⟨129, true, (344219/1000000)⟩, ⟨249, true, (72961/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [5, 78, 4, 82, 69, 11, 51], ⟨346, true, (4467/31250)⟩⟩, ⟨.polynomial 17, [70, 10, 4, 83, 34, 79, 52], ⟨369, true, (67173/500000)⟩⟩, ⟨.polynomial 56, [15, 75, 35, 87, 81, 25, 56], ⟨126, true, (30429/250000)⟩⟩, ⟨.polynomial 57, [13, 62, 12, 64, 80, 63, 55], ⟨789, true, (27213/200000)⟩⟩, ⟨.polynomial 23, [91, 61, 18, 81, 90, 38, 57], ⟨279, true, (135557/1000000)⟩⟩, ⟨.polynomial 24, [89, 62, 75, 82, 18, 23, 57], ⟨379, true, (198907/1000000)⟩⟩, ⟨.polynomial 25, [81, 63, 71, 1, 20, 24, 51], ⟨479, true, (119651/1000000)⟩⟩, ⟨.polynomial 26, [90, 88, 6], ⟨34, true, (20559/62500)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (20559/62500)⟩, ⟨479, true, (119651/1000000)⟩, ⟨379, true, (198907/1000000)⟩, ⟨279, true, (135557/1000000)⟩, ⟨789, true, (27213/200000)⟩, ⟨126, true, (30429/250000)⟩, ⟨369, true, (67173/500000)⟩, ⟨346, true, (4467/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [76, 2, 65], ⟨139, true, (384907/1000000)⟩⟩, ⟨.polynomial 37, [12, 59], ⟨69, true, (42347/250000)⟩⟩, ⟨.polynomial 58, [14, 29], ⟨469, true, (179357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [66, 10, 92, 94, 88, 5, 4], ⟨679, true, (53959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [52, 79, 32, 95, 23, 84, 36], ⟨468, true, (136439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [53, 80, 33, 96, 22, 79, 9], ⟨689, true, (29359/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [64, 71, 91, 94, 101, 28, 21], ⟨247, true, (96883/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [65, 72, 92, 95, 100, 12, 88], ⟨267, true, (99161/1000000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (99161/1000000)⟩, ⟨247, true, (96883/250000)⟩, ⟨689, true, (29359/200000)⟩, ⟨468, true, (136439/1000000)⟩, ⟨679, true, (53959/500000)⟩, ⟨469, true, (179357/1000000)⟩, ⟨69, true, (42347/250000)⟩, ⟨139, true, (384907/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [66, 73, 93, 96, 8, 21, 87], ⟨347, true, (37057/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [67, 74, 94, 97, 98, 21, 6], ⟨467, true, (167313/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [68, 75, 95, 98, 29, 33, 80], ⟨478, true, (9631/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [60, 75, 97, 39, 107, 27, 95], ⟨236, true, (124507/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,1, true⟩, [69, 6, 10, 98, 73, 63, 22], ⟨146, false, (65939/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 19, 94, 1, 107, 34, 100], ⟨16, true, (77147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [69, 20, 95, 2, 39, 34, 99], ⟨67, true, (62273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [69, 27, 20, 97, 67, 65], ⟨169, false, (503161/1000000)⟩⟩]
def state30 : List Endpoint := [⟨169, false, (503161/1000000)⟩, ⟨67, true, (62273/500000)⟩, ⟨16, true, (77147/500000)⟩, ⟨146, false, (65939/100000)⟩, ⟨236, true, (124507/1000000)⟩, ⟨478, true, (9631/62500)⟩, ⟨467, true, (167313/1000000)⟩, ⟨347, true, (37057/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨169, false, (503161/1000000)⟩, ⟨67, true, (62273/500000)⟩, ⟨16, true, (77147/500000)⟩, ⟨146, false, (65939/100000)⟩, ⟨236, true, (124507/1000000)⟩, ⟨478, true, (9631/62500)⟩, ⟨467, true, (167313/1000000)⟩, ⟨347, true, (37057/125000)⟩, ⟨267, true, (99161/1000000)⟩, ⟨247, true, (96883/250000)⟩, ⟨689, true, (29359/200000)⟩, ⟨468, true, (136439/1000000)⟩, ⟨679, true, (53959/500000)⟩, ⟨469, true, (179357/1000000)⟩, ⟨69, true, (42347/250000)⟩, ⟨139, true, (384907/1000000)⟩, ⟨479, true, (119651/1000000)⟩, ⟨279, true, (135557/1000000)⟩, ⟨126, true, (30429/250000)⟩, ⟨259, true, (621/5000)⟩, ⟨127, true, (115733/1000000)⟩, ⟨48, true, (161099/500000)⟩, ⟨124, true, (349493/500000)⟩, ⟨27, true, (119233/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 24, 25, 35, 38, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [32, 49, 20, 9, 19, 50, 45], ⟨579, true, (9631/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [4, 45, 7, 50, 23, 19], ⟨127, true, (115751/1000000)⟩⟩, ⟨.polynomial 40, [23, 39], ⟨148, true, (3721/25000)⟩⟩, ⟨.polynomial 42, [11, 47], ⟨124, true, (699011/1000000)⟩⟩, ⟨.polynomial 43, [73, 6, 59], ⟨13, true, (170147/500000)⟩⟩, ⟨.polynomial 44, [74, 6, 58], ⟨37, true, (155273/500000)⟩⟩, ⟨.polynomial 45, [73, 70, 17], ⟨48, true, (322439/1000000)⟩⟩, ⟨.polynomial 46, [8, 71, 49], ⟨78, true, (155273/500000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (155273/500000)⟩, ⟨48, true, (322439/1000000)⟩, ⟨37, true, (155273/500000)⟩, ⟨13, true, (170147/500000)⟩, ⟨124, true, (699011/1000000)⟩, ⟨148, true, (3721/25000)⟩, ⟨127, true, (115751/1000000)⟩, ⟨579, true, (9631/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [72, 22, 18], ⟨89, true, (409183/1000000)⟩⟩, ⟨.polynomial 49, [13, 17, 62], ⟨237, true, (79167/250000)⟩⟩, ⟨.polynomial 50, [70, 69, 23], ⟨249, true, (365357/1000000)⟩⟩, ⟨.polynomial 51, [9, 28, 54], ⟨129, true, (86077/250000)⟩⟩, ⟨.polynomial 52, [19, 66, 61], ⟨134, true, (60307/125000)⟩⟩, ⟨.polynomial 53, [62, 19, 57], ⟨146, true, (353313/1000000)⟩⟩, ⟨.polynomial 54, [58, 57, 26], ⟨169, true, (146959/500000)⟩⟩, ⟨.polynomial 10, [11, 60, 3, 66, 46], ⟨149, true, (25833/200000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (25833/200000)⟩, ⟨169, true, (146959/500000)⟩, ⟨146, true, (353313/1000000)⟩, ⟨134, true, (60307/125000)⟩, ⟨129, true, (86077/250000)⟩, ⟨249, true, (365357/1000000)⟩, ⟨237, true, (79167/250000)⟩, ⟨89, true, (409183/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 11, [12, 60, 34, 65, 19], ⟨127, true, (57877/500000)⟩⟩, ⟨.polynomial 55, [6, 62, 5, 67, 45], ⟨259, true, (15539/125000)⟩⟩, ⟨.polynomial 16, [5, 82, 4, 86, 73, 11, 55], ⟨346, true, (143047/1000000)⟩⟩, ⟨.polynomial 17, [74, 10, 4, 87, 34, 83, 56], ⟨369, true, (134377/1000000)⟩⟩, ⟨.polynomial 56, [15, 79, 35, 91, 85, 24, 60], ⟨126, true, (121741/1000000)⟩⟩, ⟨.polynomial 57, [13, 66, 12, 68, 84, 67, 59], ⟨789, true, (27219/200000)⟩⟩, ⟨.polynomial 23, [95, 65, 18, 85, 94, 38, 61], ⟨279, true, (135569/1000000)⟩⟩, ⟨.polynomial 24, [93, 66, 79, 86, 18, 22, 61], ⟨379, true, (198931/1000000)⟩⟩]
def state33 : List Endpoint := [⟨379, true, (198931/1000000)⟩, ⟨279, true, (135569/1000000)⟩, ⟨789, true, (27219/200000)⟩, ⟨126, true, (121741/1000000)⟩, ⟨369, true, (134377/1000000)⟩, ⟨346, true, (143047/1000000)⟩, ⟨259, true, (15539/125000)⟩, ⟨127, true, (57877/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [85, 67, 75, 1, 20, 23, 55], ⟨479, true, (119687/1000000)⟩⟩, ⟨.polynomial 26, [94, 92, 6], ⟨34, true, (329047/1000000)⟩⟩, ⟨.polynomial 34, [80, 2, 69], ⟨139, true, (384931/1000000)⟩⟩, ⟨.polynomial 37, [12, 63], ⟨69, true, (42349/250000)⟩⟩, ⟨.polynomial 58, [14, 28], ⟨469, true, (11221/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [70, 10, 96, 98, 92, 5, 4], ⟨679, true, (4317/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [56, 83, 31, 99, 23, 88, 35], ⟨468, true, (136527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [57, 84, 32, 100, 22, 83, 9], ⟨689, true, (146827/1000000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (146827/1000000)⟩, ⟨468, true, (136527/1000000)⟩, ⟨679, true, (4317/40000)⟩, ⟨469, true, (11221/62500)⟩, ⟨69, true, (42349/250000)⟩, ⟨139, true, (384931/1000000)⟩, ⟨34, true, (329047/1000000)⟩, ⟨479, true, (119687/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [68, 75, 95, 98, 105, 28, 21], ⟨247, true, (48457/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [69, 76, 96, 99, 104, 12, 92], ⟨267, true, (99167/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [70, 77, 97, 100, 8, 21, 91], ⟨347, true, (296531/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [71, 78, 98, 101, 102, 21, 6], ⟨467, true, (83713/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [72, 79, 99, 102, 29, 33, 84], ⟨478, true, (77107/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [64, 79, 101, 38, 111, 27, 99], ⟨236, true, (124517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,1, true⟩, [73, 6, 10, 102, 77, 67, 22], ⟨146, false, (164847/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [72, 19, 98, 1, 111, 34, 104], ⟨16, true, (1543/10000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (1543/10000)⟩, ⟨146, false, (164847/250000)⟩, ⟨236, true, (124517/1000000)⟩, ⟨478, true, (77107/500000)⟩, ⟨467, true, (83713/500000)⟩, ⟨347, true, (296531/1000000)⟩, ⟨267, true, (99167/1000000)⟩, ⟨247, true, (48457/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (1543/10000)⟩, ⟨146, false, (164847/250000)⟩, ⟨236, true, (124517/1000000)⟩, ⟨478, true, (77107/500000)⟩, ⟨467, true, (83713/500000)⟩, ⟨347, true, (296531/1000000)⟩, ⟨267, true, (99167/1000000)⟩, ⟨247, true, (48457/125000)⟩, ⟨689, true, (146827/1000000)⟩, ⟨468, true, (136527/1000000)⟩, ⟨679, true, (4317/40000)⟩, ⟨469, true, (11221/62500)⟩, ⟨69, true, (42349/250000)⟩, ⟨139, true, (384931/1000000)⟩, ⟨479, true, (119687/1000000)⟩, ⟨279, true, (135569/1000000)⟩, ⟨126, true, (121741/1000000)⟩, ⟨369, true, (134377/1000000)⟩, ⟨259, true, (15539/125000)⟩, ⟨127, true, (57877/500000)⟩, ⟨146, true, (353313/1000000)⟩, ⟨48, true, (322439/1000000)⟩, ⟨37, true, (155273/500000)⟩, ⟨124, true, (699011/1000000)⟩, ⟨27, true, (119233/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 22, 23, 26, 33, 34, 36, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [33, 17, 58, 2, 24, 22, 62], ⟨67, true, (2491/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [33, 21, 17, 60, 31, 30], ⟨169, false, (12579/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [34, 50, 21, 9, 20, 51, 46], ⟨579, true, (48161/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [4, 46, 7, 51, 26, 19], ⟨127, true, (57879/500000)⟩⟩, ⟨.polynomial 40, [25, 40], ⟨148, true, (18619/125000)⟩⟩, ⟨.polynomial 42, [11, 48], ⟨124, true, (699017/1000000)⟩⟩, ⟨.polynomial 43, [74, 6, 60], ⟨13, true, (3403/10000)⟩⟩, ⟨.polynomial 44, [75, 6, 59], ⟨37, true, (6211/20000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (6211/20000)⟩, ⟨13, true, (3403/10000)⟩, ⟨124, true, (699017/1000000)⟩, ⟨148, true, (18619/125000)⟩, ⟨127, true, (57879/500000)⟩, ⟨579, true, (48161/500000)⟩, ⟨169, false, (12579/25000)⟩, ⟨67, true, (2491/20000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [74, 71, 17], ⟨48, true, (322527/1000000)⟩⟩, ⟨.polynomial 46, [8, 72, 50], ⟨78, true, (6211/20000)⟩⟩, ⟨.polynomial 47, [73, 22, 18], ⟨89, true, (409223/1000000)⟩⟩, ⟨.polynomial 49, [13, 17, 63], ⟨237, true, (79171/250000)⟩⟩, ⟨.polynomial 50, [71, 70, 23], ⟨249, true, (11423/31250)⟩⟩, ⟨.polynomial 51, [9, 28, 55], ⟨129, true, (344327/1000000)⟩⟩, ⟨.polynomial 52, [19, 67, 62], ⟨134, true, (482531/1000000)⟩⟩, ⟨.polynomial 53, [63, 19, 58], ⟨146, true, (176713/500000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (176713/500000)⟩, ⟨134, true, (482531/1000000)⟩, ⟨129, true, (344327/1000000)⟩, ⟨249, true, (11423/31250)⟩, ⟨237, true, (79171/250000)⟩, ⟨89, true, (409223/1000000)⟩, ⟨78, true, (6211/20000)⟩, ⟨48, true, (322527/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [59, 58, 26], ⟨169, true, (11757/40000)⟩⟩, ⟨.polynomial 11, [11, 60, 33, 65, 18], ⟨127, true, (115759/1000000)⟩⟩, ⟨.polynomial 55, [5, 62, 4, 67, 47], ⟨259, true, (124347/1000000)⟩⟩, ⟨.polynomial 16, [4, 82, 3, 86, 73, 10, 55], ⟨346, true, (143081/1000000)⟩⟩, ⟨.polynomial 17, [74, 9, 3, 87, 33, 83, 56], ⟨369, true, (67193/500000)⟩⟩, ⟨.polynomial 56, [14, 79, 34, 91, 85, 23, 60], ⟨126, true, (30437/250000)⟩⟩, ⟨.polynomial 57, [12, 66, 11, 68, 84, 67, 59], ⟨789, true, (136101/1000000)⟩⟩, ⟨.polynomial 23, [95, 65, 17, 85, 94, 37, 61], ⟨279, true, (5423/40000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (5423/40000)⟩, ⟨789, true, (136101/1000000)⟩, ⟨126, true, (30437/250000)⟩, ⟨369, true, (67193/500000)⟩, ⟨346, true, (143081/1000000)⟩, ⟨259, true, (124347/1000000)⟩, ⟨127, true, (115759/1000000)⟩, ⟨169, true, (11757/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [93, 66, 79, 86, 17, 21, 61], ⟨379, true, (99469/500000)⟩⟩, ⟨.polynomial 25, [85, 67, 75, 1, 19, 22, 56], ⟨479, true, (119699/1000000)⟩⟩, ⟨.polynomial 26, [94, 92, 6], ⟨34, true, (329081/1000000)⟩⟩, ⟨.polynomial 34, [80, 2, 69], ⟨139, true, (192469/500000)⟩⟩, ⟨.polynomial 37, [11, 63], ⟨69, true, (847/5000)⟩⟩, ⟨.polynomial 58, [13, 27], ⟨469, true, (89797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [70, 10, 96, 98, 92, 5, 4], ⟨679, true, (107927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 83, 30, 99, 22, 88, 34], ⟨468, true, (68279/500000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (68279/500000)⟩, ⟨679, true, (107927/1000000)⟩, ⟨469, true, (89797/500000)⟩, ⟨69, true, (847/5000)⟩, ⟨139, true, (192469/500000)⟩, ⟨34, true, (329081/1000000)⟩, ⟨479, true, (119699/1000000)⟩, ⟨379, true, (99469/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (68279/500000)⟩, ⟨679, true, (107927/1000000)⟩, ⟨469, true, (89797/500000)⟩, ⟨69, true, (847/5000)⟩, ⟨139, true, (192469/500000)⟩, ⟨34, true, (329081/1000000)⟩, ⟨479, true, (119699/1000000)⟩, ⟨279, true, (5423/40000)⟩, ⟨789, true, (136101/1000000)⟩, ⟨126, true, (30437/250000)⟩, ⟨369, true, (67193/500000)⟩, ⟨259, true, (124347/1000000)⟩, ⟨127, true, (115759/1000000)⟩, ⟨146, true, (176713/500000)⟩, ⟨134, true, (482531/1000000)⟩, ⟨249, true, (11423/31250)⟩, ⟨237, true, (79171/250000)⟩, ⟨89, true, (409223/1000000)⟩, ⟨48, true, (322527/1000000)⟩, ⟨37, true, (6211/20000)⟩, ⟨13, true, (3403/10000)⟩, ⟨124, true, (699017/1000000)⟩, ⟨148, true, (18619/125000)⟩, ⟨169, false, (12579/25000)⟩, ⟨67, true, (2491/20000)⟩, ⟨146, false, (164847/250000)⟩, ⟨27, true, (119233/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 33, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [29, 51, 24, 67, 17, 50, 8], ⟨689, true, (146833/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [37, 44, 62, 65, 72, 22, 16], ⟨247, true, (77539/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [38, 45, 63, 66, 71, 11, 59], ⟨267, true, (3099/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [39, 46, 64, 67, 8, 17, 58], ⟨347, true, (148277/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [40, 47, 65, 68, 69, 17, 6], ⟨467, true, (167463/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [41, 48, 66, 69, 23, 27, 51], ⟨478, true, (154257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [36, 48, 68, 30, 78, 22, 66], ⟨236, true, (124519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 17, 64, 0, 77, 27, 70], ⟨16, true, (154301/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (154301/1000000)⟩, ⟨236, true, (124519/1000000)⟩, ⟨478, true, (154257/1000000)⟩, ⟨467, true, (167463/1000000)⟩, ⟨347, true, (148277/500000)⟩, ⟨267, true, (3099/31250)⟩, ⟨247, true, (77539/200000)⟩, ⟨689, true, (146833/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 55, 20, 6, 19, 56, 53], ⟨579, true, (48163/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [34, 53, 4, 56, 30, 18], ⟨127, true, (1447/12500)⟩⟩, ⟨.polynomial 40, [28, 47], ⟨148, true, (2328/15625)⟩⟩, ⟨.polynomial 42, [8, 55], ⟨124, true, (349509/500000)⟩⟩, ⟨.polynomial 43, [79, 4, 65], ⟨13, true, (340301/1000000)⟩⟩, ⟨.polynomial 45, [78, 75, 13], ⟨48, true, (161279/500000)⟩⟩, ⟨.polynomial 47, [76, 17, 13], ⟨89, true, (409233/1000000)⟩⟩, ⟨.polynomial 49, [8, 12, 66], ⟨237, true, (316687/1000000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (316687/1000000)⟩, ⟨89, true, (409233/1000000)⟩, ⟨48, true, (161279/500000)⟩, ⟨13, true, (340301/1000000)⟩, ⟨124, true, (349509/500000)⟩, ⟨148, true, (2328/15625)⟩, ⟨127, true, (1447/12500)⟩, ⟨579, true, (48163/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 50, [74, 73, 18], ⟨249, true, (182797/500000)⟩⟩, ⟨.polynomial 51, [7, 24, 60], ⟨129, true, (68867/200000)⟩⟩, ⟨.polynomial 52, [14, 70, 65], ⟨134, true, (241277/500000)⟩⟩, ⟨.polynomial 53, [66, 14, 63], ⟨146, true, (353463/1000000)⟩⟩, ⟨.polynomial 54, [64, 63, 21], ⟨169, true, (293927/1000000)⟩⟩, ⟨.polynomial 55, [4, 66, 3, 69, 52], ⟨259, true, (62179/500000)⟩⟩, ⟨.polynomial 16, [3, 84, 2, 88, 75, 8, 59], ⟨346, true, (143093/1000000)⟩⟩, ⟨.polynomial 17, [76, 8, 2, 89, 27, 85, 60], ⟨369, true, (33597/250000)⟩⟩]
def state42 : List Endpoint := [⟨369, true, (33597/250000)⟩, ⟨346, true, (143093/1000000)⟩, ⟨259, true, (62179/500000)⟩, ⟨169, true, (293927/1000000)⟩, ⟨146, true, (353463/1000000)⟩, ⟨134, true, (241277/500000)⟩, ⟨129, true, (68867/200000)⟩, ⟨249, true, (182797/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨369, true, (33597/250000)⟩, ⟨346, true, (143093/1000000)⟩, ⟨259, true, (62179/500000)⟩, ⟨146, true, (353463/1000000)⟩, ⟨249, true, (182797/500000)⟩, ⟨237, true, (316687/1000000)⟩, ⟨48, true, (161279/500000)⟩, ⟨13, true, (340301/1000000)⟩, ⟨124, true, (349509/500000)⟩, ⟨148, true, (2328/15625)⟩, ⟨127, true, (1447/12500)⟩, ⟨579, true, (48163/500000)⟩, ⟨478, true, (154257/1000000)⟩, ⟨479, true, (119699/1000000)⟩, ⟨37, true, (6211/20000)⟩, ⟨169, false, (12579/25000)⟩, ⟨67, true, (2491/20000)⟩, ⟨27, true, (119233/1000000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 4, 7, 8, 10, 11, 12, 13, 14, 15, 18, 30, 43, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 23, [56, 32, 8, 47, 55, 13, 28], ⟨279, true, (16947/125000)⟩⟩, ⟨.polynomial 24, [54, 33, 43, 48, 8, 12, 28], ⟨379, true, (9947/50000)⟩⟩, ⟨.polynomial 25, [47, 34, 40, 1, 10, 13, 24], ⟨479, true, (59851/500000)⟩⟩, ⟨.polynomial 34, [43, 1, 35], ⟨139, true, (19247/50000)⟩⟩, ⟨.polynomial 58, [7, 19], ⟨469, true, (179613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [35, 6, 56, 57, 52, 3, 2], ⟨679, true, (13491/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 45, 22, 58, 12, 49, 18], ⟨468, true, (136569/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [33, 39, 54, 57, 63, 15, 11], ⟨247, true, (96927/250000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (96927/250000)⟩, ⟨468, true, (136569/1000000)⟩, ⟨679, true, (13491/125000)⟩, ⟨469, true, (179613/1000000)⟩, ⟨139, true, (19247/50000)⟩, ⟨479, true, (59851/500000)⟩, ⟨379, true, (9947/50000)⟩, ⟨279, true, (16947/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [34, 40, 55, 58, 59, 11, 3], ⟨467, true, (6699/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [35, 41, 56, 59, 15, 18, 44], ⟨478, true, (154273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [31, 41, 58, 26, 67, 15, 56], ⟨236, true, (3113/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [35, 11, 55, 0, 66, 18, 60], ⟨16, true, (77151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [36, 12, 56, 1, 29, 26, 59], ⟨67, true, (124551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 49, 23, 5, 15, 50, 47], ⟨579, true, (96327/1000000)⟩⟩, ⟨.polynomial 43, [66, 2, 55], ⟨13, true, (170151/500000)⟩⟩, ⟨.polynomial 45, [66, 63, 8], ⟨48, true, (322569/1000000)⟩⟩]
def state44 : List Endpoint := [⟨48, true, (322569/1000000)⟩, ⟨13, true, (170151/500000)⟩, ⟨579, true, (96327/1000000)⟩, ⟨67, true, (124551/1000000)⟩, ⟨16, true, (77151/500000)⟩, ⟨236, true, (3113/25000)⟩, ⟨478, true, (154273/1000000)⟩, ⟨467, true, (6699/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨48, true, (322569/1000000)⟩, ⟨13, true, (170151/500000)⟩, ⟨579, true, (96327/1000000)⟩, ⟨67, true, (124551/1000000)⟩, ⟨16, true, (77151/500000)⟩, ⟨236, true, (3113/25000)⟩, ⟨478, true, (154273/1000000)⟩, ⟨467, true, (6699/40000)⟩, ⟨679, true, (13491/125000)⟩, ⟨139, true, (19247/50000)⟩, ⟨169, false, (12579/25000)⟩, ⟨357, false, (67739/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 31, 34, 35, 36, 41, 42, 43, 45, 48, 49, 50, 52, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [21, 7, 19], ⟨146, true, (14139/40000)⟩⟩, ⟨.polynomial 54, [20, 19, 9], ⟨169, true, (36741/125000)⟩⟩, ⟨.polynomial 56, [3, 28, 11, 37, 32, 7, 19], ⟨126, true, (487/4000)⟩⟩, ⟨.polynomial 24, [37, 21, 27, 31, 4, 5, 19], ⟨379, true, (198941/1000000)⟩⟩, ⟨.polynomial 59, [9, 1, 27], ⟨123, true, (33927/100000)⟩⟩, ⟨.polynomial 58, [4, 15], ⟨469, true, (179619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [19, 28, 9, 39, 6, 31, 12], ⟨468, true, (136573/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [22, 25, 35, 38, 42, 4, 33], ⟨267, true, (99169/1000000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (99169/1000000)⟩, ⟨468, true, (136573/1000000)⟩, ⟨469, true, (179619/1000000)⟩, ⟨123, true, (33927/100000)⟩, ⟨379, true, (198941/1000000)⟩, ⟨126, true, (487/4000)⟩, ⟨169, true, (36741/125000)⟩, ⟨146, true, (14139/40000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [23, 26, 36, 39, 40, 7, 2], ⟨467, true, (167479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, true⟩, [21, 31, 1, 14, 23, 20], ⟨356, false, (30523/50000)⟩⟩, ⟨.polynomial 42, [2, 29], ⟨124, true, (699019/1000000)⟩⟩, ⟨.polynomial 45, [43, 40, 4], ⟨48, true, (322573/1000000)⟩⟩, ⟨.polynomial 49, [17, 4, 34], ⟨237, true, (316689/1000000)⟩⟩, ⟨.polynomial 53, [34, 4, 32], ⟨146, true, (353479/1000000)⟩⟩]
def state46 : List Endpoint := [⟨146, true, (353479/1000000)⟩, ⟨237, true, (316689/1000000)⟩, ⟨48, true, (322573/1000000)⟩, ⟨124, true, (699019/1000000)⟩, ⟨356, false, (30523/50000)⟩, ⟨467, true, (167479/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-322573/1000000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-33927/100000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-3113/25000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-77151/500000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-316689/1000000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-198941/1000000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-99169/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-13491/125000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-353479/1000000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation25
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (132687361/100000000)
end CoordinateRelation25
def factor25 : Polynomial := [((30523/50000),[4, 13]), ((71641361/100000000),[2, 13]), ((-30523/50000),[12]), ((-71641361/100000000),[2]), ((-132687361/100000000),[6, 13]), ((132687361/100000000),[6]), ((132687361/100000000),[7, 12]), ((-132687361/100000000),[4, 7])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-699019/1000000),[])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (322573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((322573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (33927/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((33927/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (3113/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((3113/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (77151/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((77151/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (316689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((316689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (198941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((198941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (99169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((99169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (13491/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((13491/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (353479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((353479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (5421/10000) (3049/10000) (132687361/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (5421/10000) (36741/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (36741/125000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (30523/50000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((30523/50000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨124, true, (699019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((699019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((5161/40000),(310311/1000000)), ((140947/1000000),(406981/1000000)), ((667933/1000000),(21481/25000)), ((450247/1000000),(394423/500000)), ((667933/1000000),(21481/25000)), ((313349/500000),(394423/500000)), ((294547/1000000),(125651/250000)), ((221869/1000000),(416731/1000000)), ((35181/250000),(298207/1000000)), ((2477/5000),(139677/200000)), ((821233/1000000),1), ((5161/40000),(29529/62500)), ((83761/200000),(31657/55000)), ((183253/200000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(244709/500000)), ((529671/1000000),(220/251)), ((435787/1000000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((43301/200000),(161721/250000)), ((31/251),(134121/250000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(276961/500000)), ((370523/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(435787/1000000)⟩, ⟨0,11,false,(276961/500000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨1,12,true,(370523/1000000)⟩, ⟨2,1,false,(244709/500000)⟩, ⟨3,4,true,(151977/250000)⟩, ⟨3,5,false,(204049/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(236147/500000)), ((529671/1000000),(220/251)), ((435787/1000000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((222757/1000000),(73121/125000)), ((165367/1000000),(502659/1000000)), ((134259/1000000),(110777/200000)), ((13143/31250),(156699/200000)), ((702049/1000000),1), ((31/251),(276961/500000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(879949/1000000)⟩, ⟨4,7,true,(165367/1000000)⟩, ⟨5,6,true,(222757/1000000)⟩, ⟨6,6,false,(73121/125000)⟩, ⟨6,7,false,(502659/1000000)⟩, ⟨7,1,false,(236147/500000)⟩, ⟨7,9,true,(13143/31250)⟩, ⟨8,8,true,(134259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(236147/500000)), ((529671/1000000),(220/251)), ((435787/1000000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((63087/250000),(73121/125000)), ((43301/200000),(49799/100000)), ((134259/1000000),(354139/1000000)), ((461527/1000000),(750499/1000000)), ((702049/1000000),1), ((31/251),(276961/500000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨9,8,false,(550997/1000000)⟩, ⟨10,6,true,(63087/250000)⟩, ⟨11,8,false,(452787/1000000)⟩, ⟨12,9,false,(750499/1000000)⟩, ⟨13,7,true,(43301/200000)⟩, ⟨14,8,false,(354139/1000000)⟩, ⟨14,9,true,(461527/1000000)⟩, ⟨15,7,false,(49799/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((135037/1000000),(236147/500000)), ((151977/250000),(865741/1000000)), ((435787/1000000),(203051/250000)), ((151977/250000),(865741/1000000)), ((76029/125000),(203051/250000)), ((134993/500000),(73121/125000)), ((43301/200000),(49799/100000)), ((134259/1000000),(354139/1000000)), ((461527/1000000),(750499/1000000)), ((702049/1000000),1), ((31/251),(276961/500000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(134993/500000)⟩, ⟨17,3,false,(204049/250000)⟩, ⟨18,2,true,(151977/250000)⟩, ⟨19,2,false,(865741/1000000)⟩, ⟨20,4,false,(865741/1000000)⟩, ⟨21,3,false,(203051/250000)⟩, ⟨22,5,false,(203051/250000)⟩, ⟨23,1,true,(135037/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(236147/500000)), ((151977/250000),(865741/1000000)), ((223039/500000),(203051/250000)), ((151977/250000),(865741/1000000)), ((153/250),(203051/250000)), ((134993/500000),(73121/125000)), ((43301/200000),(230037/500000)), ((134259/1000000),(354139/1000000)), ((115879/250000),(750499/1000000)), ((702049/1000000),1), ((31/251),(489631/1000000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨24,9,true,(115879/250000)⟩, ⟨25,7,false,(230037/500000)⟩, ⟨26,0,true,(63637/500000)⟩, ⟨27,1,true,(6789/50000)⟩, ⟨0,3,true,(223039/500000)⟩, ⟨0,11,false,(489631/1000000)⟩, ⟨1,0,false,(163739/500000)⟩, ⟨1,5,true,(153/250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(224013/500000)), ((151977/250000),(432097/500000)), ((223039/500000),(203051/250000)), ((64703/100000),(865741/1000000)), ((153/250),(797121/1000000)), ((134993/500000),(73121/125000)), ((43301/200000),(230037/500000)), ((134259/1000000),(354139/1000000)), ((115879/250000),(750499/1000000)), ((156783/200000),1), ((31851/250000),(489631/1000000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup5 : List Cut := [⟨1,12,true,(20367/50000)⟩, ⟨28,11,true,(31851/250000)⟩, ⟨2,1,false,(224013/500000)⟩, ⟨29,2,false,(432097/500000)⟩, ⟨29,10,true,(156783/200000)⟩, ⟨3,4,true,(64703/100000)⟩, ⟨3,5,false,(797121/1000000)⟩, ⟨3,13,true,(45099/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(442223/1000000)), ((151977/250000),(432097/500000)), ((223039/500000),(203051/250000)), ((64703/100000),(865741/1000000)), ((153/250),(797121/1000000)), ((134993/500000),(256401/500000)), ((220309/1000000),(17619/40000)), ((138837/1000000),(312503/1000000)), ((475717/1000000),(709463/1000000)), ((156783/200000),1), ((31851/250000),(489631/1000000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup6 : List Cut := [⟨6,6,false,(256401/500000)⟩, ⟨6,7,false,(17619/40000)⟩, ⟨7,1,false,(442223/1000000)⟩, ⟨8,8,true,(138837/1000000)⟩, ⟨12,9,false,(709463/1000000)⟩, ⟨13,7,true,(220309/1000000)⟩, ⟨14,8,false,(312503/1000000)⟩, ⟨14,9,true,(475717/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63837/500000),(163739/500000)), ((6789/50000),(429613/1000000)), ((64703/100000),(21527/25000)), ((223039/500000),(797121/1000000)), ((64703/100000),(432097/500000)), ((153/250),(797121/1000000)), ((288607/1000000),(256401/500000)), ((220309/1000000),(17619/40000)), ((138837/1000000),(312503/1000000)), ((475717/1000000),(709463/1000000)), ((156783/200000),1), ((63837/500000),(489631/1000000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup7 : List Cut := [⟨16,1,false,(429613/1000000)⟩, ⟨16,6,true,(288607/1000000)⟩, ⟨17,3,false,(797121/1000000)⟩, ⟨18,2,true,(64703/100000)⟩, ⟨18,4,false,(432097/500000)⟩, ⟨30,0,true,(63837/500000)⟩, ⟨31,11,true,(63837/500000)⟩, ⟨19,2,false,(21527/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128857/1000000),(163739/500000)), ((139601/1000000),(429613/1000000)), ((64703/100000),(21527/25000)), ((450247/1000000),(795037/1000000)), ((64703/100000),(21527/25000)), ((153/250),(795037/1000000)), ((288607/1000000),(256401/500000)), ((220309/1000000),(17619/40000)), ((138837/1000000),(312503/1000000)), ((475717/1000000),(709463/1000000)), ((156783/200000),1), ((63837/500000),(29529/62500)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup8 : List Cut := [⟨20,4,false,(21527/25000)⟩, ⟨21,3,false,(795037/1000000)⟩, ⟨22,5,false,(795037/1000000)⟩, ⟨23,1,true,(69677/500000)⟩, ⟨26,0,true,(128857/1000000)⟩, ⟨27,1,true,(139601/1000000)⟩, ⟨0,3,true,(450247/1000000)⟩, ⟨0,11,false,(29529/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128857/1000000),(310311/1000000)), ((139601/1000000),(429613/1000000)), ((64703/100000),(860389/1000000)), ((450247/1000000),(795037/1000000)), ((667933/1000000),(21527/25000)), ((313349/500000),(795037/1000000)), ((288607/1000000),(256401/500000)), ((220309/1000000),(17619/40000)), ((138837/1000000),(312503/1000000)), ((475717/1000000),(709463/1000000)), ((821233/1000000),1), ((128901/1000000),(29529/62500)), ((83761/200000),(31657/55000)), ((45099/50000),1)]
def cutGroup9 : List Cut := [⟨1,0,false,(310311/1000000)⟩, ⟨1,5,true,(613583/1000000)⟩, ⟨1,12,true,(83761/200000)⟩, ⟨28,11,true,(128901/1000000)⟩, ⟨32,5,true,(313349/500000)⟩, ⟨29,2,false,(860389/1000000)⟩, ⟨29,10,true,(821233/1000000)⟩, ⟨3,4,true,(667933/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128857/1000000),(310311/1000000)), ((139601/1000000),(414011/1000000)), ((64703/100000),(860389/1000000)), ((450247/1000000),(795037/1000000)), ((667933/1000000),(21527/25000)), ((313349/500000),(197431/250000)), ((288607/1000000),(125651/250000)), ((220309/1000000),(416731/1000000)), ((35181/250000),(312503/1000000)), ((2477/5000),(139677/200000)), ((821233/1000000),1), ((128901/1000000),(29529/62500)), ((83761/200000),(31657/55000)), ((183253/200000),1)]
def cutGroup10 : List Cut := [⟨3,5,false,(197431/250000)⟩, ⟨3,13,true,(183253/200000)⟩, ⟨6,6,false,(125651/250000)⟩, ⟨6,7,false,(416731/1000000)⟩, ⟨7,1,false,(414011/1000000)⟩, ⟨8,8,true,(35181/250000)⟩, ⟨33,9,true,(2477/5000)⟩, ⟨12,9,false,(139677/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((5161/40000),(310311/1000000)), ((139601/1000000),(406981/1000000)), ((667933/1000000),(860389/1000000)), ((450247/1000000),(197431/250000)), ((667933/1000000),(860389/1000000)), ((313349/500000),(197431/250000)), ((294547/1000000),(125651/250000)), ((221869/1000000),(416731/1000000)), ((35181/250000),(298207/1000000)), ((2477/5000),(139677/200000)), ((821233/1000000),1), ((128901/1000000),(29529/62500)), ((83761/200000),(31657/55000)), ((183253/200000),1)]
def cutGroup11 : List Cut := [⟨13,7,true,(221869/1000000)⟩, ⟨14,8,false,(298207/1000000)⟩, ⟨16,1,false,(406981/1000000)⟩, ⟨16,6,true,(294547/1000000)⟩, ⟨17,3,false,(197431/250000)⟩, ⟨18,2,true,(667933/1000000)⟩, ⟨18,4,false,(860389/1000000)⟩, ⟨30,0,true,(5161/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨31,11,true,(5161/40000)⟩, ⟨19,2,false,(21481/25000)⟩, ⟨20,4,false,(21481/25000)⟩, ⟨21,3,false,(394423/500000)⟩, ⟨22,5,false,(394423/500000)⟩, ⟨23,1,true,(140947/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  exact coordinate_bounds p hbox hs hstate46


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-167295256201/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-8477302651/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-18227230367/275000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-51823017533/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1884505839/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-259522161/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((9967769157/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4385100123/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) false) := by
    apply Bracket.fact_intro (2,7,9) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
            [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((49022867/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-165329/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-184863/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-30320505399/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-608602699791/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1405965609537/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-158563903979/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-60320338659/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((77700611181/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-8441033987/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-70601262819/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb20 := (Bracket.fact (2,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
          [(1,[5, 10]), (-1,[0, 10])] ((659821/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (1,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨158, false, (20023063713/25000000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨149, false, (2374319937/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨146, false, (566977/1000000)⟩, ⟨145, false, (13122893931/25000000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨249, false, (366974134537/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨239, false, (718293/1000000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨235, false, (718293/1000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨58, false, (34839/40000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨48, false, (659821/1000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨24, false, (101013130567/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (60320338659/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (1405965609537/11000000000000)⟩, ⟨149, true, (127419/1000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (80459844741/500000000000)⟩, ⟨145, true, (105577/500000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (184863/500000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (322335929151/1000000000000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (303277855839/1000000000000)⟩, ⟨128, true, (312121623421/1000000000000)⟩, ⟨249, true, (4513987203171/11000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (2223634064951/5500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93190841689/1000000000000)⟩, ⟨49, true, (3635697501/11000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨39, true, (534696471437/1000000000000)⟩, ⟨38, true, (99069450823/1000000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨29, true, (32999086281/200000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4178827373/20000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (3298767651/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((3298767651/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (297322092061/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((297322092061/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (20023063713/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((20023063713/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (421232033213/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((421232033213/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (520557054819/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((520557054819/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (2374319937/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((2374319937/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (659821/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((659821/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (566977/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((566977/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (13122893931/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((13122893931/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (46851198953/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((46851198953/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (21481/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((21481/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (394423/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((394423/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (16464047431/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((16464047431/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (600055088877/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((600055088877/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (2969895945607/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((2969895945607/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (44497838511/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((44497838511/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (381871851557/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((381871851557/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (366974134537/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((366974134537/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (566821209513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((566821209513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (394423/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((394423/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (718293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((718293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (283311279939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((283311279939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (718293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((718293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (283311279939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((283311279939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (20887953397/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((20887953397/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (659821/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((659821/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (34839/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((34839/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (14173614901/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((14173614901/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (659821/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((659821/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (659821/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((659821/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (21107721783/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((21107721783/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (14173614901/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((14173614901/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3607437067/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3607437067/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (101013130567/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((101013130567/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,8) true (60320338659/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
              [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-60320338659/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,9) false (1405965609537/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
              [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1405965609537/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,9) false (127419/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 true
              [(-1,[13]), (-1,[5, 12]), (1,[5]), (1,[3, 12])] ((-127419/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (80459844741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-80459844741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (105577/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-105577/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (184863/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-184863/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (667933/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-667933/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (70589669367/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-70589669367/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (322335929151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-322335929151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (3519/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-3519/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (303277855839/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-303277855839/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (312121623421/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-312121623421/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (4513987203171/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-4513987203171/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (118128148443/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-118128148443/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (2223634064951/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-2223634064951/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (93190841689/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-93190841689/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (3635697501/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-3635697501/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1392562933/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1392562933/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (534696471437/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-534696471437/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (99069450823/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-99069450823/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (667933/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-667933/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (32999086281/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-32999086281/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (4178827373/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-4178827373/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,6,9⟩
def clause : Clause := [[(-1,[12, 169]), (1,[16, 129]), (-1,[19, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(1,[134, 168]), (-1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (1,[137, 158]), (-1,[138, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,1,6⟩
def clause : Clause := [[(-1,[29, 169]), (-1,[19, 269]), (1,[69, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,1,6,7⟩
def clause : Clause := [[(1,[19, 679]), (-1,[69, 179]), (-1,[79, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (-1,[137, 49]), (1,[347, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (-1,[178, 49]), (1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 9 5 1 7 8
def clause : Clause := [[(-1,[157, 89]), (-1,[178, 59]), (1,[578, 19]), (-1,[158, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 0 4 7 9
def clause : Clause := [[(1,[47, 129]), (-1,[479, 12]), (-1,[79, 124]), (-1,[49, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 3 4 6 8
def clause : Clause := [[(-1,[346, 178]), (1,[468, 137]), (-1,[368, 147]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (1,[124, 67]), (-1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [[(1,[134, 678]), (-1,[146, 378]), (-1,[136, 478]), (-1,[346, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (1,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (9,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (1,[789, 14]), (-1,[89, 147]), (-1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (1,[479]), (-1,[149]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,0,2,1,9⟩
def clause : Clause := [[(-1,[24, 149]), (-1,[14, 249]), (1,[49, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(-1,[145, 167]), (1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 6 2 3 7 8
def clause : Clause := [[(-1,[237, 68]), (-1,[378, 26]), (1,[278, 36]), (-1,[238, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (8,4,5,9,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (-1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(1,[47, 789]), (-1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(-1,[145, 79]), (-1,[159, 47]), (1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 7 0 4 5 6
def clause : Clause := [[(-1,[45, 267]), (-1,[456, 27]), (1,[56, 247]), (-1,[46, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.supportPent (4,5,9,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 6 2 3 1 8
def clause : Clause := [[(-1,[123, 68]), (-1,[138, 26]), (1,[128, 36]), (-1,[238, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C107.terms (by simpa [C107.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 79, 53], ⟨13, true, (27919/100000)⟩⟩, ⟨.polynomial 1, [59, 53, 46], ⟨134, true, (101667/200000)⟩⟩, ⟨.polynomial 2, [8, 47, 37], ⟨478, false, (473821/1000000)⟩⟩, ⟨.polynomial 3, [45, 43, 38], ⟨158, true, (427281/1000000)⟩⟩, ⟨.polynomial 4, [71, 64, 70, 67, 21], ⟨126, true, (63183/500000)⟩⟩, ⟨.polynomial 5, [93, 62, 90, 64, 37], ⟨358, true, (6589/62500)⟩⟩, ⟨.polynomial 6, [91, 62, 90, 63, 38], ⟨389, true, (104169/1000000)⟩⟩, ⟨.polynomial 7, [95, 60, 94, 62, 38], ⟨356, true, (219131/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (219131/1000000)⟩, ⟨389, true, (104169/1000000)⟩, ⟨358, true, (6589/62500)⟩, ⟨126, true, (63183/500000)⟩, ⟨158, true, (427281/1000000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨134, true, (101667/200000)⟩, ⟨13, true, (27919/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 65, 77, 6, 31], ⟨138, true, (5169/40000)⟩⟩, ⟨.polynomial 9, [79, 66, 78, 67, 32], ⟨378, true, (98697/1000000)⟩⟩, ⟨.polynomial 10, [69, 51, 65, 56, 18], ⟨359, true, (143277/1000000)⟩⟩, ⟨.polynomial 11, [103, 55, 88, 78, 25], ⟨14, true, (95131/250000)⟩⟩, ⟨.polynomial 12, [104, 48, 89, 7, 26], ⟨16, true, (113343/1000000)⟩⟩, ⟨.polynomial 13, [12, 54, 90, 68, 22], ⟨15, true, (311557/1000000)⟩⟩, ⟨.polynomial 14, [29, 25, 86, 59, 81], ⟨137, false, (215509/1000000)⟩⟩, ⟨.polynomial 15, [82, 52, 10, 60, 30], ⟨146, true, (342911/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (342911/1000000)⟩, ⟨137, false, (215509/1000000)⟩, ⟨15, true, (311557/1000000)⟩, ⟨16, true, (113343/1000000)⟩, ⟨14, true, (95131/250000)⟩, ⟨359, true, (143277/1000000)⟩, ⟨378, true, (98697/1000000)⟩, ⟨138, true, (5169/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 51, 80, 61, 22], ⟨127, true, (14181/100000)⟩⟩, ⟨.polynomial 16, [84, 52, 81, 62, 32], ⟨148, true, (105139/250000)⟩⟩, ⟨.polynomial 17, [73, 63, 70, 67, 29], ⟨157, true, (51819/500000)⟩⟩, ⟨.polynomial 18, [72, 1, 10, 3, 30], ⟨168, true, (52877/500000)⟩⟩, ⟨.polynomial 19, [75, 55, 11, 1, 22], ⟨137, true, (94279/1000000)⟩⟩, ⟨.polynomial 20, [110, 57, 98, 81, 35], ⟨69, true, (66651/500000)⟩⟩, ⟨.polynomial 21, [106, 63, 99, 11, 31], ⟨59, true, (32907/250000)⟩⟩, ⟨.polynomial 22, [1, 57, 97, 59, 47], ⟨679, true, (100963/1000000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (100963/1000000)⟩, ⟨59, true, (32907/250000)⟩, ⟨69, true, (66651/500000)⟩, ⟨137, true, (94279/1000000)⟩, ⟨168, true, (52877/500000)⟩, ⟨157, true, (51819/500000)⟩, ⟨148, true, (105139/250000)⟩, ⟨127, true, (14181/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [6, 112, 15, 107, 81, 10, 35], ⟨58, true, (438449/1000000)⟩⟩, ⟨.polynomial 24, [80, 99, 66, 111, 14, 103, 34], ⟨57, true, (7439/50000)⟩⟩, ⟨.polynomial 25, [24, 102, 10, 111, 79, 107, 51], ⟨346, true, (162459/1000000)⟩⟩, ⟨.polynomial 26, [25, 101, 72, 111, 6, 107, 51], ⟨347, true, (67493/200000)⟩⟩, ⟨.polynomial 27, [12, 102, 65, 108, 73, 6, 52], ⟨467, true, (3951/20000)⟩⟩, ⟨.polynomial 28, [74, 102, 64, 109, 11, 103, 53], ⟨478, true, (70731/250000)⟩⟩, ⟨.polynomial 29, [11, 103, 65, 7, 26, 104, 54], ⟨578, true, (30899/125000)⟩⟩, ⟨.polynomial 30, [74, 123, 105, 98, 111, 14, 45], ⟨47, true, (11417/50000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (11417/50000)⟩, ⟨578, true, (30899/125000)⟩, ⟨478, true, (70731/250000)⟩, ⟨467, true, (3951/20000)⟩, ⟨347, true, (67493/200000)⟩, ⟨346, true, (162459/1000000)⟩, ⟨57, true, (7439/50000)⟩, ⟨58, true, (438449/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [73, 0, 109, 80, 9, 77, 59], ⟨479, true, (69119/500000)⟩⟩, ⟨.polynomial 32, [108, 74, 106, 14, 107, 29, 60], ⟨789, true, (94881/500000)⟩⟩, ⟨.polynomial 33, [122, 69, 28, 112, 119, 15, 60], ⟨137, true, (18873/200000)⟩⟩, ⟨.polynomial 34, [101, 69, 95, 80, 100, 72, 50], ⟨469, true, (124639/500000)⟩⟩, ⟨.polynomial 35, [9, 71, 86, 81, 93, 73, 21], ⟨468, true, (37593/250000)⟩⟩, ⟨.polynomial 36, [131, 74, 25, 99, 129, 8, 56], ⟨67, true, (101043/1000000)⟩⟩, ⟨.polynomial 37, [22, 28, 91, 8, 11, 73, 49], ⟨678, true, (95411/1000000)⟩⟩, ⟨.polynomial 38, [133, 73, 106, 113, 131, 6, 68], ⟨279, true, (78313/500000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (78313/500000)⟩, ⟨678, true, (95411/1000000)⟩, ⟨67, true, (101043/1000000)⟩, ⟨468, true, (37593/250000)⟩, ⟨469, true, (124639/500000)⟩, ⟨137, true, (18873/200000)⟩, ⟨789, true, (94881/500000)⟩, ⟨479, true, (69119/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (78313/500000)⟩, ⟨678, true, (95411/1000000)⟩, ⟨67, true, (101043/1000000)⟩, ⟨468, true, (37593/250000)⟩, ⟨469, true, (124639/500000)⟩, ⟨137, true, (18873/200000)⟩, ⟨789, true, (94881/500000)⟩, ⟨47, true, (11417/50000)⟩, ⟨578, true, (30899/125000)⟩, ⟨478, true, (70731/250000)⟩, ⟨467, true, (3951/20000)⟩, ⟨347, true, (67493/200000)⟩, ⟨346, true, (162459/1000000)⟩, ⟨57, true, (7439/50000)⟩, ⟨58, true, (438449/1000000)⟩, ⟨679, true, (100963/1000000)⟩, ⟨168, true, (52877/500000)⟩, ⟨157, true, (51819/500000)⟩, ⟨127, true, (14181/100000)⟩, ⟨16, true, (113343/1000000)⟩, ⟨359, true, (143277/1000000)⟩, ⟨138, true, (5169/40000)⟩, ⟨356, true, (219131/1000000)⟩, ⟨389, true, (104169/1000000)⟩, ⟨358, true, (6589/62500)⟩, ⟨126, true, (63183/500000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨13, true, (27919/100000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨158, false, (20023063713/25000000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨149, false, (2374319937/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨146, false, (566977/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨239, false, (718293/1000000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨235, false, (718293/1000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨58, false, (34839/40000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨48, false, (659821/1000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨24, false, (101013130567/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (80459844741/500000000000)⟩, ⟨145, true, (105577/500000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (184863/500000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨49, true, (3635697501/11000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨39, true, (534696471437/1000000000000)⟩, ⟨38, true, (99069450823/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4178827373/20000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 106, 107, 108, 109, 111, 114, 116, 117, 118, 120, 122, 123, 124, 125, 127, 128, 130, 131, 132, 133, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [96, 60, 74, 86, 27, 64, 53], ⟨379, true, (264929/1000000)⟩⟩, ⟨.polynomial 40, [84, 61, 71, 1, 83, 65, 44], ⟨479, true, (78289/500000)⟩⟩, ⟨.polynomial 41, [97, 93, 14], ⟨34, true, (348459/1000000)⟩⟩, ⟨.polynomial 42, [98, 5, 74], ⟨37, true, (287043/1000000)⟩⟩, ⟨.polynomial 43, [11, 93, 70], ⟨14, true, (20717/50000)⟩⟩, ⟨.polynomial 44, [96, 92, 8], ⟨48, true, (84093/250000)⟩⟩, ⟨.polynomial 45, [25, 93, 22], ⟨18, true, (312097/1000000)⟩⟩, ⟨.polynomial 46, [92, 32, 79], ⟨123, true, (156183/500000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (156183/500000)⟩, ⟨18, true, (312097/1000000)⟩, ⟨48, true, (84093/250000)⟩, ⟨14, true, (20717/50000)⟩, ⟨37, true, (287043/1000000)⟩, ⟨34, true, (348459/1000000)⟩, ⟨479, true, (78289/500000)⟩, ⟨379, true, (264929/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [53, 26, 74], ⟨247, false, (138509/250000)⟩⟩, ⟨.polynomial 48, [90, 87, 13], ⟨249, true, (217639/500000)⟩⟩, ⟨.polynomial 49, [35, 89, 26], ⟨128, true, (1016/3125)⟩⟩, ⟨.polynomial 50, [53, 51, 72], ⟨128, false, (145909/200000)⟩⟩, ⟨.polynomial 51, [92, 91, 13], ⟨278, true, (281411/1000000)⟩⟩, ⟨.polynomial 52, [24, 18, 79], ⟨134, true, (52483/100000)⟩⟩, ⟨.polynomial 53, [19, 13, 74], ⟨139, true, (226147/500000)⟩⟩, ⟨.polynomial 54, [81, 25, 77], ⟨146, true, (7671/20000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (7671/20000)⟩, ⟨139, true, (226147/500000)⟩, ⟨134, true, (52483/100000)⟩, ⟨278, true, (281411/1000000)⟩, ⟨128, false, (145909/200000)⟩, ⟨128, true, (1016/3125)⟩, ⟨249, true, (217639/500000)⟩, ⟨247, false, (138509/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [82, 25, 77], ⟨148, true, (117231/250000)⟩⟩, ⟨.polynomial 56, [34, 25, 78], ⟨158, true, (44383/100000)⟩⟩, ⟨.polynomial 57, [80, 78, 33], ⟨169, true, (286963/1000000)⟩⟩, ⟨.polynomial 58, [80, 79, 25], ⟨189, true, (187881/500000)⟩⟩, ⟨.polynomial 59, [14, 79], ⟨248, true, (170301/1000000)⟩⟩, ⟨.polynomial 60, [109, 50], ⟨16, true, (80527/500000)⟩⟩, ⟨.polynomial 61, [3, 72], ⟨69, true, (18043/100000)⟩⟩, ⟨.polynomial 62, [7, 57], ⟨168, true, (27233/200000)⟩⟩]
def state7 : List Endpoint := [⟨168, true, (27233/200000)⟩, ⟨69, true, (18043/100000)⟩, ⟨16, true, (80527/500000)⟩, ⟨248, true, (170301/1000000)⟩, ⟨189, true, (187881/500000)⟩, ⟨169, true, (286963/1000000)⟩, ⟨158, true, (44383/100000)⟩, ⟨148, true, (117231/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [7, 59], ⟨468, true, (26129/125000)⟩⟩, ⟨.polynomial 64, [5, 54], ⟨689, true, (21691/100000)⟩⟩, ⟨.polynomial 65, [12], ⟨145, false, (47517/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 39, 118, 122, 40, 100, 96], ⟨567, true, (22353/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [86, 40, 119, 123, 114, 27, 26], ⟨679, true, (30839/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [86, 101, 7, 124, 122, 14], ⟨369, true, (161903/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [85, 96, 119, 37, 84, 81], ⟨78, false, (566821/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [84, 48, 120, 44, 125, 55, 52], ⟨378, true, (4321/40000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (4321/40000)⟩, ⟨78, false, (566821/1000000)⟩, ⟨369, true, (161903/1000000)⟩, ⟨679, true, (30839/250000)⟩, ⟨567, true, (22353/125000)⟩, ⟨145, false, (47517/100000)⟩, ⟨689, true, (21691/100000)⟩, ⟨468, true, (26129/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [83, 8, 119, 10, 134, 24, 116], ⟨236, true, (123919/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [83, 93, 119, 122, 134, 115, 23], ⟨247, true, (418893/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [84, 94, 120, 123, 132, 59, 112], ⟨267, true, (10117/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [85, 95, 121, 124, 32, 21, 110], ⟨347, true, (344823/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [86, 96, 122, 125, 132, 110, 56], ⟨357, true, (40023/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [87, 97, 123, 126, 129, 107, 104], ⟨457, true, (167361/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [88, 98, 124, 127, 129, 22, 42], ⟨467, true, (101209/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [89, 99, 125, 128, 53, 21, 102], ⟨578, true, (263503/1000000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (263503/1000000)⟩, ⟨467, true, (101209/500000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨357, true, (40023/100000)⟩, ⟨347, true, (344823/1000000)⟩, ⟨267, true, (10117/100000)⟩, ⟨247, true, (418893/1000000)⟩, ⟨236, true, (123919/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨578, true, (263503/1000000)⟩, ⟨467, true, (101209/500000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨357, true, (40023/100000)⟩, ⟨347, true, (344823/1000000)⟩, ⟨267, true, (10117/100000)⟩, ⟨247, true, (418893/1000000)⟩, ⟨236, true, (123919/1000000)⟩, ⟨378, true, (4321/40000)⟩, ⟨78, false, (566821/1000000)⟩, ⟨369, true, (161903/1000000)⟩, ⟨679, true, (30839/250000)⟩, ⟨567, true, (22353/125000)⟩, ⟨145, false, (47517/100000)⟩, ⟨689, true, (21691/100000)⟩, ⟨468, true, (26129/125000)⟩, ⟨168, true, (27233/200000)⟩, ⟨69, true, (18043/100000)⟩, ⟨16, true, (80527/500000)⟩, ⟨248, true, (170301/1000000)⟩, ⟨148, true, (117231/250000)⟩, ⟨146, true, (7671/20000)⟩, ⟨278, true, (281411/1000000)⟩, ⟨128, false, (145909/200000)⟩, ⟨128, true, (1016/3125)⟩, ⟨249, true, (217639/500000)⟩, ⟨247, false, (138509/250000)⟩, ⟨18, true, (312097/1000000)⟩, ⟨14, true, (20717/50000)⟩, ⟨37, true, (287043/1000000)⟩, ⟨279, true, (78313/500000)⟩, ⟨137, true, (18873/200000)⟩, ⟨47, true, (11417/50000)⟩, ⟨478, true, (70731/250000)⟩, ⟨57, true, (7439/50000)⟩, ⟨127, true, (14181/100000)⟩, ⟨359, true, (143277/1000000)⟩, ⟨138, true, (5169/40000)⟩, ⟨356, true, (219131/1000000)⟩, ⟨389, true, (104169/1000000)⟩, ⟨358, true, (6589/62500)⟩, ⟨126, true, (63183/500000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨158, false, (20023063713/25000000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨149, false, (2374319937/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨239, false, (718293/1000000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨235, false, (718293/1000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨58, false, (34839/40000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨24, false, (101013130567/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨49, true, (3635697501/11000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨39, true, (534696471437/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4178827373/20000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 27, 28, 29, 30, 31, 33, 35, 36, 40, 45, 47, 49, 53, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 108, 110, 112, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 126, 127, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 81, 41, 7, 22, 8, 74], ⟨678, true, (63637/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [61, 11, 87, 8, 101, 30, 93], ⟨67, true, (118123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 23, 43, 90, 93, 86, 39], ⟨368, true, (9727/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [62, 80, 38, 9, 66, 64], ⟨237, false, (249911/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 81, 39, 10, 95, 88, 41], ⟨378, true, (28059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [64, 82, 40, 11, 64], ⟨147, false, (228143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [32, 7, 11, 94, 95, 41], ⟨126, true, (37633/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [33, 8, 12, 95, 66, 1], ⟨146, false, (13767/25000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (13767/25000)⟩, ⟨126, true, (37633/250000)⟩, ⟨147, false, (228143/1000000)⟩, ⟨378, true, (28059/250000)⟩, ⟨237, false, (249911/500000)⟩, ⟨368, true, (9727/100000)⟩, ⟨67, true, (118123/1000000)⟩, ⟨678, true, (63637/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 85, 39, 12, 90, 88], ⟨157, true, (26001/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 86, 40, 13, 45, 87, 85], ⟨579, true, (98927/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 85, 11, 87, 114, 112, 111], ⟨27, true, (31103/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [60, 85, 44, 88, 39, 38], ⟨17, true, (102389/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [61, 86, 45, 89, 71, 31], ⟨247, false, (67809/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [62, 87, 46, 90, 102, 37], ⟨127, true, (71821/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [63, 88, 47, 91, 66, 98], ⟨347, false, (553367/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,9, true⟩, [64, 89, 48, 92, 98, 65, 54], ⟨379, false, (438507/1000000)⟩⟩]
def state11 : List Endpoint := [⟨379, false, (438507/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨127, true, (71821/500000)⟩, ⟨247, false, (67809/125000)⟩, ⟨17, true, (102389/1000000)⟩, ⟨27, true, (31103/250000)⟩, ⟨579, true, (98927/1000000)⟩, ⟨157, true, (26001/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 90, 16, 7, 54, 97, 13], ⟨367, true, (541/5000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [61, 28, 90, 92, 65, 64], ⟨479, false, (395581/1000000)⟩⟩, ⟨.polynomial 66, [38, 77], ⟨248, true, (182283/1000000)⟩⟩, ⟨.polynomial 67, [24, 94], ⟨124, true, (35051/50000)⟩⟩, ⟨.polynomial 0, [118, 38, 101], ⟨13, true, (173527/500000)⟩⟩, ⟨.polynomial 68, [119, 19, 4], ⟨37, true, (319323/1000000)⟩⟩, ⟨.polynomial 69, [54, 10, 99], ⟨14, true, (423729/1000000)⟩⟩, ⟨.polynomial 70, [118, 116, 38], ⟨48, true, (49379/125000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (49379/125000)⟩, ⟨14, true, (423729/1000000)⟩, ⟨37, true, (319323/1000000)⟩, ⟨13, true, (173527/500000)⟩, ⟨124, true, (35051/50000)⟩, ⟨248, true, (182283/1000000)⟩, ⟨479, false, (395581/1000000)⟩, ⟨367, true, (541/5000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [58, 12, 15], ⟨15, true, (355173/1000000)⟩⟩, ⟨.polynomial 72, [43, 118, 41], ⟨18, true, (390219/1000000)⟩⟩, ⟨.polynomial 73, [24, 119, 25], ⟨78, true, (338397/1000000)⟩⟩, ⟨.polynomial 74, [120, 44, 41], ⟨89, true, (24517/50000)⟩⟩, ⟨.polynomial 75, [35, 21, 109], ⟨123, true, (367451/1000000)⟩⟩, ⟨.polynomial 76, [36, 34, 12], ⟨237, true, (333289/1000000)⟩⟩, ⟨.polynomial 77, [23, 117, 46], ⟨128, true, (379697/1000000)⟩⟩, ⟨.polynomial 78, [17, 61, 104], ⟨129, true, (98317/250000)⟩⟩]
def state13 : List Endpoint := [⟨129, true, (98317/250000)⟩, ⟨128, true, (379697/1000000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨123, true, (367451/1000000)⟩, ⟨89, true, (24517/50000)⟩, ⟨78, true, (338397/1000000)⟩, ⟨18, true, (390219/1000000)⟩, ⟨15, true, (355173/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨129, true, (98317/250000)⟩, ⟨128, true, (379697/1000000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨123, true, (367451/1000000)⟩, ⟨89, true, (24517/50000)⟩, ⟨78, true, (338397/1000000)⟩, ⟨18, true, (390219/1000000)⟩, ⟨15, true, (355173/1000000)⟩, ⟨48, true, (49379/125000)⟩, ⟨14, true, (423729/1000000)⟩, ⟨37, true, (319323/1000000)⟩, ⟨13, true, (173527/500000)⟩, ⟨124, true, (35051/50000)⟩, ⟨248, true, (182283/1000000)⟩, ⟨479, false, (395581/1000000)⟩, ⟨379, false, (438507/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨127, true, (71821/500000)⟩, ⟨247, false, (67809/125000)⟩, ⟨27, true, (31103/250000)⟩, ⟨579, true, (98927/1000000)⟩, ⟨157, true, (26001/250000)⟩, ⟨378, true, (28059/250000)⟩, ⟨237, false, (249911/500000)⟩, ⟨368, true, (9727/100000)⟩, ⟨67, true, (118123/1000000)⟩, ⟨678, true, (63637/500000)⟩, ⟨578, true, (263503/1000000)⟩, ⟨467, true, (101209/500000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨357, true, (40023/100000)⟩, ⟨347, true, (344823/1000000)⟩, ⟨267, true, (10117/100000)⟩, ⟨236, true, (123919/1000000)⟩, ⟨78, false, (566821/1000000)⟩, ⟨679, true, (30839/250000)⟩, ⟨567, true, (22353/125000)⟩, ⟨145, false, (47517/100000)⟩, ⟨168, true, (27233/200000)⟩, ⟨69, true, (18043/100000)⟩, ⟨148, true, (117231/250000)⟩, ⟨128, false, (145909/200000)⟩, ⟨249, true, (217639/500000)⟩, ⟨137, true, (18873/200000)⟩, ⟨358, true, (6589/62500)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨158, false, (20023063713/25000000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨149, false, (2374319937/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨239, false, (718293/1000000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨235, false, (718293/1000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨58, false, (34839/40000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨24, false, (101013130567/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨49, true, (3635697501/11000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨39, true, (534696471437/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4178827373/20000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 44, 45, 48, 49, 52, 55, 57, 63, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [31, 43, 80], ⟨134, true, (133047/250000)⟩⟩, ⟨.polynomial 79, [81, 29, 79], ⟨146, true, (194209/500000)⟩⟩, ⟨.polynomial 80, [23, 38, 80], ⟨156, true, (93957/250000)⟩⟩, ⟨.polynomial 3, [24, 30, 80], ⟨158, true, (460507/1000000)⟩⟩, ⟨.polynomial 81, [82, 80, 39], ⟨169, true, (77339/250000)⟩⟩, ⟨.polynomial 82, [109, 5, 107, 47, 67], ⟨29, true, (23801/125000)⟩⟩, ⟨.polynomial 83, [9, 19, 98, 18, 47], ⟨234, true, (90587/500000)⟩⟩, ⟨.polynomial 84, [19, 39, 97, 24, 25], ⟨126, true, (38841/250000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (38841/250000)⟩, ⟨234, true, (90587/500000)⟩, ⟨29, true, (23801/125000)⟩, ⟨169, true, (77339/250000)⟩, ⟨158, true, (460507/1000000)⟩, ⟨156, true, (93957/250000)⟩, ⟨146, true, (194209/500000)⟩, ⟨134, true, (133047/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [113, 52, 108, 100, 73], ⟨38, true, (100129/1000000)⟩⟩, ⟨.polynomial 5, [109, 96, 0, 97, 83], ⟨358, true, (105631/1000000)⟩⟩, ⟨.polynomial 8, [13, 97, 102, 9, 76], ⟨138, true, (73829/500000)⟩⟩, ⟨.polynomial 86, [4, 51, 23, 98, 66], ⟨248, true, (190343/1000000)⟩⟩, ⟨.polynomial 10, [100, 91, 97, 93, 49], ⟨359, true, (39569/250000)⟩⟩, ⟨.polynomial 87, [95, 92, 94, 9, 50], ⟨589, true, (27083/250000)⟩⟩, ⟨.polynomial 88, [23, 91, 20, 94, 66], ⟨17, true, (114723/1000000)⟩⟩, ⟨.polynomial 89, [27, 94, 15, 98, 75], ⟨149, true, (194089/1000000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (194089/1000000)⟩, ⟨17, true, (114723/1000000)⟩, ⟨589, true, (27083/250000)⟩, ⟨359, true, (39569/250000)⟩, ⟨248, true, (190343/1000000)⟩, ⟨138, true, (73829/500000)⟩, ⟨358, true, (105631/1000000)⟩, ⟨38, true, (100129/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [28, 93, 17, 96, 68], ⟨127, true, (38081/250000)⟩⟩, ⟨.polynomial 19, [102, 94, 6, 38, 65], ⟨137, true, (96731/1000000)⟩⟩, ⟨.polynomial 90, [116, 38, 111, 5, 33], ⟨59, true, (77097/500000)⟩⟩, ⟨.polynomial 91, [61, 98, 19, 100, 70], ⟨259, true, (162267/1000000)⟩⟩, ⟨.polynomial 23, [60, 120, 9, 117, 107, 27, 75], ⟨58, true, (491053/1000000)⟩⟩, ⟨.polynomial 92, [33, 114, 5, 40, 63, 6, 79], ⟨47, true, (257931/1000000)⟩⟩, ⟨.polynomial 93, [107, 116, 19, 13, 106, 1, 90], ⟨356, true, (55097/250000)⟩⟩, ⟨.polynomial 26, [22, 116, 103, 121, 5, 118, 90], ⟨347, true, (2159/6250)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (2159/6250)⟩, ⟨356, true, (55097/250000)⟩, ⟨47, true, (257931/1000000)⟩, ⟨58, true, (491053/1000000)⟩, ⟨259, true, (162267/1000000)⟩, ⟨59, true, (77097/500000)⟩, ⟨137, true, (96731/1000000)⟩, ⟨127, true, (38081/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [22, 117, 102, 119, 104, 63, 91], ⟨467, true, (110117/500000)⟩⟩, ⟨.polynomial 28, [105, 29, 102, 120, 65, 118, 92], ⟨478, true, (315839/1000000)⟩⟩, ⟨.polynomial 94, [66, 59, 15, 116, 113, 18, 81], ⟨268, true, (109387/1000000)⟩⟩, ⟨.polynomial 95, [47, 38, 120, 112, 8, 9, 80], ⟨57, true, (163419/1000000)⟩⟩, ⟨.polynomial 96, [40, 52, 68, 61, 16, 112, 69], ⟨346, true, (197381/1000000)⟩⟩, ⟨.polynomial 97, [13, 62, 29, 0, 71, 113, 91], ⟨369, true, (180207/1000000)⟩⟩, ⟨.polynomial 98, [133, 110, 2, 42, 49, 113, 101], ⟨257, true, (121443/500000)⟩⟩, ⟨.polynomial 99, [50, 15, 124, 43, 25, 111, 102], ⟨279, true, (507/3125)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (507/3125)⟩, ⟨257, true, (121443/500000)⟩, ⟨369, true, (180207/1000000)⟩, ⟨346, true, (197381/1000000)⟩, ⟨57, true, (163419/1000000)⟩, ⟨268, true, (109387/1000000)⟩, ⟨478, true, (315839/1000000)⟩, ⟨467, true, (110117/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨279, true, (507/3125)⟩, ⟨257, true, (121443/500000)⟩, ⟨369, true, (180207/1000000)⟩, ⟨346, true, (197381/1000000)⟩, ⟨57, true, (163419/1000000)⟩, ⟨268, true, (109387/1000000)⟩, ⟨478, true, (315839/1000000)⟩, ⟨467, true, (110117/500000)⟩, ⟨347, true, (2159/6250)⟩, ⟨356, true, (55097/250000)⟩, ⟨47, true, (257931/1000000)⟩, ⟨58, true, (491053/1000000)⟩, ⟨259, true, (162267/1000000)⟩, ⟨59, true, (77097/500000)⟩, ⟨127, true, (38081/250000)⟩, ⟨149, true, (194089/1000000)⟩, ⟨17, true, (114723/1000000)⟩, ⟨589, true, (27083/250000)⟩, ⟨359, true, (39569/250000)⟩, ⟨138, true, (73829/500000)⟩, ⟨358, true, (105631/1000000)⟩, ⟨38, true, (100129/1000000)⟩, ⟨126, true, (38841/250000)⟩, ⟨169, true, (77339/250000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨89, true, (24517/50000)⟩, ⟨78, true, (338397/1000000)⟩, ⟨18, true, (390219/1000000)⟩, ⟨48, true, (49379/125000)⟩, ⟨37, true, (319323/1000000)⟩, ⟨13, true, (173527/500000)⟩, ⟨124, true, (35051/50000)⟩, ⟨479, false, (395581/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨247, false, (67809/125000)⟩, ⟨27, true, (31103/250000)⟩, ⟨579, true, (98927/1000000)⟩, ⟨157, true, (26001/250000)⟩, ⟨378, true, (28059/250000)⟩, ⟨237, false, (249911/500000)⟩, ⟨67, true, (118123/1000000)⟩, ⟨678, true, (63637/500000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨357, true, (40023/100000)⟩, ⟨267, true, (10117/100000)⟩, ⟨78, false, (566821/1000000)⟩, ⟨168, true, (27233/200000)⟩, ⟨148, true, (117231/250000)⟩, ⟨128, false, (145909/200000)⟩, ⟨249, true, (217639/500000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨158, false, (20023063713/25000000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨239, false, (718293/1000000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨58, false, (34839/40000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨24, false, (101013130567/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4178827373/20000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 34, 36, 37, 38, 40, 42, 43, 44, 46, 48, 50, 51, 52, 53, 54, 55, 57, 58, 61, 62, 64, 66, 70, 72, 73, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 100, [4, 47, 26, 85, 11, 83, 74], ⟨578, true, (73411/250000)⟩⟩, ⟨.polynomial 101, [27, 16, 26, 84, 96, 48, 75], ⟨789, true, (117373/500000)⟩⟩, ⟨.polynomial 33, [102, 82, 22, 18, 23, 39, 74], ⟨137, true, (97189/1000000)⟩⟩, ⟨.polynomial 34, [95, 82, 94, 86, 52, 84, 66], ⟨469, true, (64923/250000)⟩⟩, ⟨.polynomial 39, [104, 83, 91, 99, 34, 40, 77], ⟨379, true, (279689/1000000)⟩⟩, ⟨.polynomial 40, [98, 84, 90, 5, 36, 41, 69], ⟨479, true, (6577/40000)⟩⟩, ⟨.polynomial 41, [105, 103, 9], ⟨34, true, (383381/1000000)⟩⟩, ⟨.polynomial 43, [17, 23, 90], ⟨14, true, (232827/500000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (232827/500000)⟩, ⟨34, true, (383381/1000000)⟩, ⟨479, true, (6577/40000)⟩, ⟨379, true, (279689/1000000)⟩, ⟨469, true, (64923/250000)⟩, ⟨137, true, (97189/1000000)⟩, ⟨789, true, (117373/500000)⟩, ⟨578, true, (73411/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [12, 24, 45], ⟨15, true, (191073/500000)⟩⟩, ⟨.polynomial 103, [25, 104, 88], ⟨19, true, (300723/1000000)⟩⟩, ⟨.polynomial 103, [26, 80, 105], ⟨179, false, (86029/500000)⟩⟩, ⟨.polynomial 48, [103, 102, 7], ⟨249, true, (111423/250000)⟩⟩, ⟨.polynomial 104, [13, 26, 49], ⟨125, true, (249607/500000)⟩⟩, ⟨.polynomial 49, [35, 18, 59], ⟨128, true, (100229/250000)⟩⟩, ⟨.polynomial 51, [58, 19, 55], ⟨278, true, (337831/1000000)⟩⟩, ⟨.polynomial 52, [23, 12, 98], ⟨134, true, (535629/1000000)⟩⟩]
def state19 : List Endpoint := [⟨134, true, (535629/1000000)⟩, ⟨278, true, (337831/1000000)⟩, ⟨128, true, (100229/250000)⟩, ⟨125, true, (249607/500000)⟩, ⟨249, true, (111423/250000)⟩, ⟨179, false, (86029/500000)⟩, ⟨19, true, (300723/1000000)⟩, ⟨15, true, (191073/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [99, 23, 97], ⟨146, true, (203117/500000)⟩⟩, ⟨.polynomial 55, [100, 23, 97], ⟨148, true, (501839/1000000)⟩⟩, ⟨.polynomial 105, [101, 50, 7], ⟨149, false, (474639/1000000)⟩⟩, ⟨.polynomial 56, [56, 18, 99], ⟨158, true, (61331/125000)⟩⟩, ⟨.polynomial 58, [100, 99, 18], ⟨189, true, (210373/500000)⟩⟩, ⟨.polynomial 59, [49, 99], ⟨248, true, (1/5)⟩⟩, ⟨.polynomial 60, [12, 74], ⟨16, true, (173593/1000000)⟩⟩, ⟨.polynomial 61, [46, 93], ⟨69, true, (194509/1000000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (194509/1000000)⟩, ⟨16, true, (173593/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨189, true, (210373/500000)⟩, ⟨158, true, (61331/125000)⟩, ⟨149, false, (474639/1000000)⟩, ⟨148, true, (501839/1000000)⟩, ⟨146, true, (203117/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [7, 80], ⟨168, true, (72109/500000)⟩⟩, ⟨.polynomial 64, [4, 77], ⟨689, true, (242877/1000000)⟩⟩, ⟨.polynomial 106, [8, 77], ⟨489, true, (11137/62500)⟩⟩, ⟨.polynomial 107, [18], ⟨13, true, (191073/500000)⟩⟩, ⟨.polynomial 65, [12], ⟨145, false, (464371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [106, 32, 126, 128, 33, 72, 71], ⟨567, true, (48613/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [107, 33, 127, 129, 125, 25, 24], ⟨679, true, (12627/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [107, 117, 8, 130, 57, 69, 111], ⟨678, true, (17393/125000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (17393/125000)⟩, ⟨679, true, (12627/100000)⟩, ⟨567, true, (48613/250000)⟩, ⟨145, false, (464371/1000000)⟩, ⟨13, true, (191073/500000)⟩, ⟨489, true, (11137/62500)⟩, ⟨689, true, (242877/1000000)⟩, ⟨168, true, (72109/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [106, 115, 48, 42, 53, 121, 51], ⟨378, true, (115371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [107, 116, 49, 43, 46, 117, 115], ⟨579, true, (813/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [104, 113, 129, 50, 138, 65, 22], ⟨247, true, (432697/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [105, 114, 130, 51, 138, 22, 47], ⟨257, true, (256207/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [106, 115, 131, 52, 137, 58, 127], ⟨267, true, (108271/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [107, 116, 132, 53, 30, 21, 125], ⟨347, true, (356019/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [108, 117, 133, 54, 138, 125, 56], ⟨357, true, (407883/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [109, 118, 134, 55, 50, 19, 56], ⟨578, true, (36959/125000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (36959/125000)⟩, ⟨357, true, (407883/1000000)⟩, ⟨347, true, (356019/1000000)⟩, ⟨267, true, (108271/1000000)⟩, ⟨257, true, (256207/1000000)⟩, ⟨247, true, (432697/1000000)⟩, ⟨579, true, (813/8000)⟩, ⟨378, true, (115371/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨578, true, (36959/125000)⟩, ⟨357, true, (407883/1000000)⟩, ⟨347, true, (356019/1000000)⟩, ⟨267, true, (108271/1000000)⟩, ⟨257, true, (256207/1000000)⟩, ⟨247, true, (432697/1000000)⟩, ⟨579, true, (813/8000)⟩, ⟨378, true, (115371/1000000)⟩, ⟨678, true, (17393/125000)⟩, ⟨679, true, (12627/100000)⟩, ⟨567, true, (48613/250000)⟩, ⟨145, false, (464371/1000000)⟩, ⟨13, true, (191073/500000)⟩, ⟨489, true, (11137/62500)⟩, ⟨689, true, (242877/1000000)⟩, ⟨168, true, (72109/500000)⟩, ⟨69, true, (194509/1000000)⟩, ⟨16, true, (173593/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨149, false, (474639/1000000)⟩, ⟨148, true, (501839/1000000)⟩, ⟨146, true, (203117/500000)⟩, ⟨278, true, (337831/1000000)⟩, ⟨128, true, (100229/250000)⟩, ⟨249, true, (111423/250000)⟩, ⟨14, true, (232827/500000)⟩, ⟨137, true, (97189/1000000)⟩, ⟨279, true, (507/3125)⟩, ⟨369, true, (180207/1000000)⟩, ⟨57, true, (163419/1000000)⟩, ⟨268, true, (109387/1000000)⟩, ⟨478, true, (315839/1000000)⟩, ⟨467, true, (110117/500000)⟩, ⟨356, true, (55097/250000)⟩, ⟨47, true, (257931/1000000)⟩, ⟨127, true, (38081/250000)⟩, ⟨149, true, (194089/1000000)⟩, ⟨359, true, (39569/250000)⟩, ⟨138, true, (73829/500000)⟩, ⟨358, true, (105631/1000000)⟩, ⟨126, true, (38841/250000)⟩, ⟨237, true, (333289/1000000)⟩, ⟨18, true, (390219/1000000)⟩, ⟨37, true, (319323/1000000)⟩, ⟨124, true, (35051/50000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨247, false, (67809/125000)⟩, ⟨27, true, (31103/250000)⟩, ⟨237, false, (249911/500000)⟩, ⟨67, true, (118123/1000000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨78, false, (566821/1000000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨158, false, (20023063713/25000000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨239, false, (718293/1000000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 28, 32, 37, 40, 42, 44, 45, 46, 47, 49, 50, 54, 55, 58, 59, 60, 62, 64, 67, 69, 71, 73, 74, 75, 79, 80, 82, 85, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141, 142, 144, 145] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [51, 8, 97, 49, 104, 41, 95], ⟨236, true, (16553/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 88, 41, 0, 23, 8, 82], ⟨678, true, (69659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [72, 30, 94, 1, 49, 45, 98], ⟨67, true, (130183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 24, 43, 96, 98, 93, 41], ⟨368, true, (99443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 88, 39, 9, 99, 94, 42], ⟨378, true, (6149/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [74, 89, 40, 10, 74], ⟨147, false, (8153/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [52, 38, 9, 99, 50, 41], ⟨126, true, (166029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [53, 39, 10, 100, 76, 1], ⟨146, false, (132777/250000)⟩⟩]
def state23 : List Endpoint := [⟨146, false, (132777/250000)⟩, ⟨126, true, (166029/1000000)⟩, ⟨147, false, (8153/40000)⟩, ⟨378, true, (6149/50000)⟩, ⟨368, true, (99443/1000000)⟩, ⟨67, true, (130183/1000000)⟩, ⟨678, true, (69659/500000)⟩, ⟨236, true, (16553/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [54, 40, 11, 101, 60, 28, 89], ⟨168, false, (342761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [71, 93, 35, 11, 97, 95], ⟨157, true, (2619/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 92, 42, 94, 113, 112, 111], ⟨27, true, (125569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [70, 92, 42, 95, 36, 53], ⟨17, true, (120633/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [71, 93, 43, 96, 81, 30], ⟨247, false, (269143/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [72, 94, 44, 97, 57, 36], ⟨127, true, (77657/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [73, 95, 45, 98, 105, 75, 53], ⟨357, false, (582297/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [74, 96, 46, 99, 28, 69], ⟨789, false, (448657/1000000)⟩⟩]
def state24 : List Endpoint := [⟨789, false, (448657/1000000)⟩, ⟨357, false, (582297/1000000)⟩, ⟨127, true, (77657/500000)⟩, ⟨247, false, (269143/500000)⟩, ⟨17, true, (120633/1000000)⟩, ⟨27, true, (125569/1000000)⟩, ⟨157, true, (2619/25000)⟩, ⟨168, false, (342761/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 97, 16, 6, 49, 103, 12], ⟨367, true, (54317/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [72, 26, 97, 99, 36, 75], ⟨479, false, (49401/125000)⟩⟩, ⟨.polynomial 67, [21, 100], ⟨124, true, (708121/1000000)⟩⟩, ⟨.polynomial 69, [53, 7, 103], ⟨14, true, (117891/250000)⟩⟩, ⟨.polynomial 72, [37, 117, 35], ⟨18, true, (410811/1000000)⟩⟩, ⟨.polynomial 73, [18, 118, 19], ⟨78, true, (362501/1000000)⟩⟩, ⟨.polynomial 74, [119, 38, 36], ⟨89, true, (265193/500000)⟩⟩, ⟨.polynomial 75, [22, 16, 110], ⟨123, true, (391453/1000000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (391453/1000000)⟩, ⟨89, true, (265193/500000)⟩, ⟨78, true, (362501/1000000)⟩, ⟨18, true, (410811/1000000)⟩, ⟨14, true, (117891/250000)⟩, ⟨124, true, (708121/1000000)⟩, ⟨479, false, (49401/125000)⟩, ⟨367, true, (54317/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 76, [23, 27, 7], ⟨237, true, (349329/1000000)⟩⟩, ⟨.polynomial 108, [94, 118, 18], ⟨146, false, (529817/1000000)⟩⟩, ⟨.polynomial 109, [30, 12, 16], ⟨125, true, (516281/1000000)⟩⟩, ⟨.polynomial 77, [20, 57, 42], ⟨128, true, (209817/500000)⟩⟩, ⟨.polynomial 78, [14, 55, 108], ⟨129, true, (205277/500000)⟩⟩, ⟨.polynomial 110, [32, 59, 27], ⟨278, true, (22311/62500)⟩⟩, ⟨.polynomial 1, [32, 56, 114], ⟨134, true, (17069/31250)⟩⟩, ⟨.polynomial 80, [21, 41, 113], ⟨156, true, (98053/250000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (98053/250000)⟩, ⟨134, true, (17069/31250)⟩, ⟨278, true, (22311/62500)⟩, ⟨129, true, (205277/500000)⟩, ⟨128, true, (209817/500000)⟩, ⟨125, true, (516281/1000000)⟩, ⟨146, false, (529817/1000000)⟩, ⟨237, true, (349329/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨156, true, (98053/250000)⟩, ⟨134, true, (17069/31250)⟩, ⟨278, true, (22311/62500)⟩, ⟨129, true, (205277/500000)⟩, ⟨128, true, (209817/500000)⟩, ⟨125, true, (516281/1000000)⟩, ⟨146, false, (529817/1000000)⟩, ⟨237, true, (349329/1000000)⟩, ⟨123, true, (391453/1000000)⟩, ⟨89, true, (265193/500000)⟩, ⟨78, true, (362501/1000000)⟩, ⟨18, true, (410811/1000000)⟩, ⟨14, true, (117891/250000)⟩, ⟨124, true, (708121/1000000)⟩, ⟨479, false, (49401/125000)⟩, ⟨367, true, (54317/500000)⟩, ⟨789, false, (448657/1000000)⟩, ⟨357, false, (582297/1000000)⟩, ⟨127, true, (77657/500000)⟩, ⟨247, false, (269143/500000)⟩, ⟨27, true, (125569/1000000)⟩, ⟨168, false, (342761/1000000)⟩, ⟨378, true, (6149/50000)⟩, ⟨368, true, (99443/1000000)⟩, ⟨67, true, (130183/1000000)⟩, ⟨678, true, (69659/500000)⟩, ⟨236, true, (16553/125000)⟩, ⟨357, true, (407883/1000000)⟩, ⟨347, true, (356019/1000000)⟩, ⟨267, true, (108271/1000000)⟩, ⟨257, true, (256207/1000000)⟩, ⟨247, true, (432697/1000000)⟩, ⟨579, true, (813/8000)⟩, ⟨679, true, (12627/100000)⟩, ⟨567, true, (48613/250000)⟩, ⟨145, false, (464371/1000000)⟩, ⟨13, true, (191073/500000)⟩, ⟨168, true, (72109/500000)⟩, ⟨69, true, (194509/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨149, false, (474639/1000000)⟩, ⟨148, true, (501839/1000000)⟩, ⟨146, true, (203117/500000)⟩, ⟨249, true, (111423/250000)⟩, ⟨57, true, (163419/1000000)⟩, ⟨149, true, (194089/1000000)⟩, ⟨359, true, (39569/250000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 47, 48, 50, 51, 52, 53, 56, 61, 68, 69, 77, 80, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 81, [78, 76, 33], ⟨169, true, (31227/100000)⟩⟩, ⟨.polynomial 111, [100, 6, 99, 91, 67], ⟨25, true, (52613/250000)⟩⟩, ⟨.polynomial 82, [101, 5, 100, 45, 68], ⟨29, true, (197749/1000000)⟩⟩, ⟨.polynomial 83, [11, 42, 94, 16, 53], ⟨234, true, (197583/1000000)⟩⟩, ⟨.polynomial 84, [17, 33, 93, 22, 23], ⟨126, true, (33853/200000)⟩⟩, ⟨.polynomial 8, [13, 91, 96, 6, 73], ⟨138, true, (76949/500000)⟩⟩, ⟨.polynomial 112, [93, 0, 92, 90, 65], ⟨358, true, (53103/500000)⟩⟩, ⟨.polynomial 113, [106, 52, 19, 50, 73], ⟨49, true, (13403/40000)⟩⟩]
def state27 : List Endpoint := [⟨49, true, (13403/40000)⟩, ⟨358, true, (53103/500000)⟩, ⟨138, true, (76949/500000)⟩, ⟨126, true, (33853/200000)⟩, ⟨234, true, (197583/1000000)⟩, ⟨29, true, (197749/1000000)⟩, ⟨25, true, (52613/250000)⟩, ⟨169, true, (31227/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 86, [4, 49, 21, 94, 67], ⟨248, true, (209179/1000000)⟩⟩, ⟨.polynomial 114, [105, 41, 53, 55, 26], ⟨59, true, (16099/100000)⟩⟩, ⟨.polynomial 10, [97, 89, 94, 91, 45], ⟨359, true, (161957/1000000)⟩⟩, ⟨.polynomial 88, [23, 88, 22, 91, 67], ⟨17, true, (7773/62500)⟩⟩, ⟨.polynomial 89, [25, 91, 15, 94, 76], ⟨149, true, (199733/1000000)⟩⟩, ⟨.polynomial 16, [26, 90, 17, 93, 69], ⟨127, true, (79477/500000)⟩⟩, ⟨.polynomial 115, [15, 91, 8, 94, 70], ⟨137, true, (49339/500000)⟩⟩, ⟨.polynomial 116, [97, 93, 95, 15, 21], ⟨157, true, (10591/100000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (10591/100000)⟩, ⟨137, true, (49339/500000)⟩, ⟨127, true, (79477/500000)⟩, ⟨149, true, (199733/1000000)⟩, ⟨17, true, (7773/62500)⟩, ⟨359, true, (161957/1000000)⟩, ⟨59, true, (16099/100000)⟩, ⟨248, true, (209179/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 117, [79, 67, 47, 93, 18], ⟨147, false, (45647/250000)⟩⟩, ⟨.polynomial 91, [60, 96, 20, 98, 57], ⟨259, true, (167771/1000000)⟩⟩, ⟨.polynomial 118, [25, 111, 40, 115, 109, 42, 79], ⟨36, true, (93377/1000000)⟩⟩, ⟨.polynomial 92, [32, 111, 6, 39, 62, 7, 81], ⟨47, true, (16941/62500)⟩⟩, ⟨.polynomial 27, [62, 112, 98, 12, 100, 58, 89], ⟨467, true, (229161/1000000)⟩⟩, ⟨.polynomial 28, [101, 30, 98, 13, 62, 113, 90], ⟨478, true, (334821/1000000)⟩⟩, ⟨.polynomial 94, [63, 48, 16, 111, 108, 17, 81], ⟨268, true, (61171/500000)⟩⟩, ⟨.polynomial 95, [55, 59, 115, 107, 13, 8, 80], ⟨57, true, (171451/1000000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (171451/1000000)⟩, ⟨268, true, (61171/500000)⟩, ⟨478, true, (334821/1000000)⟩, ⟨467, true, (229161/1000000)⟩, ⟨47, true, (16941/62500)⟩, ⟨36, true, (93377/1000000)⟩, ⟨259, true, (167771/1000000)⟩, ⟨147, false, (45647/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 96, [37, 47, 65, 50, 15, 107, 74], ⟨346, true, (214279/1000000)⟩⟩, ⟨.polynomial 99, [45, 12, 117, 38, 22, 105, 97], ⟨279, true, (16569/100000)⟩⟩, ⟨.polynomial 101, [36, 13, 35, 106, 118, 67, 98], ⟨789, true, (255221/1000000)⟩⟩, ⟨.polynomial 119, [113, 22, 18, 110, 118, 69, 48], ⟨234, true, (212903/1000000)⟩⟩, ⟨.polynomial 34, [117, 104, 116, 108, 71, 106, 91], ⟨469, true, (52809/200000)⟩⟩, ⟨.polynomial 120, [128, 28, 41, 117, 127, 0, 95], ⟨69, true, (197167/1000000)⟩⟩, ⟨.polynomial 39, [126, 106, 114, 122, 66, 62, 101], ⟨379, true, (287631/1000000)⟩⟩, ⟨.polynomial 40, [121, 107, 113, 5, 44, 63, 95], ⟨479, true, (168801/1000000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (168801/1000000)⟩, ⟨379, true, (287631/1000000)⟩, ⟨69, true, (197167/1000000)⟩, ⟨469, true, (52809/200000)⟩, ⟨234, true, (212903/1000000)⟩, ⟨789, true, (255221/1000000)⟩, ⟨279, true, (16569/100000)⟩, ⟨346, true, (214279/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨479, true, (168801/1000000)⟩, ⟨379, true, (287631/1000000)⟩, ⟨69, true, (197167/1000000)⟩, ⟨469, true, (52809/200000)⟩, ⟨234, true, (212903/1000000)⟩, ⟨789, true, (255221/1000000)⟩, ⟨279, true, (16569/100000)⟩, ⟨346, true, (214279/1000000)⟩, ⟨57, true, (171451/1000000)⟩, ⟨268, true, (61171/500000)⟩, ⟨478, true, (334821/1000000)⟩, ⟨467, true, (229161/1000000)⟩, ⟨47, true, (16941/62500)⟩, ⟨36, true, (93377/1000000)⟩, ⟨259, true, (167771/1000000)⟩, ⟨147, false, (45647/250000)⟩, ⟨157, true, (10591/100000)⟩, ⟨137, true, (49339/500000)⟩, ⟨127, true, (79477/500000)⟩, ⟨149, true, (199733/1000000)⟩, ⟨17, true, (7773/62500)⟩, ⟨359, true, (161957/1000000)⟩, ⟨59, true, (16099/100000)⟩, ⟨358, true, (53103/500000)⟩, ⟨138, true, (76949/500000)⟩, ⟨126, true, (33853/200000)⟩, ⟨25, true, (52613/250000)⟩, ⟨78, true, (362501/1000000)⟩, ⟨18, true, (410811/1000000)⟩, ⟨124, true, (708121/1000000)⟩, ⟨479, false, (49401/125000)⟩, ⟨367, true, (54317/500000)⟩, ⟨789, false, (448657/1000000)⟩, ⟨27, true, (125569/1000000)⟩, ⟨378, true, (6149/50000)⟩, ⟨678, true, (69659/500000)⟩, ⟨236, true, (16553/125000)⟩, ⟨357, true, (407883/1000000)⟩, ⟨347, true, (356019/1000000)⟩, ⟨267, true, (108271/1000000)⟩, ⟨257, true, (256207/1000000)⟩, ⟨567, true, (48613/250000)⟩, ⟨168, true, (72109/500000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨457, true, (167361/1000000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 30, 42, 43, 45, 46, 47, 48, 52, 54, 57, 58, 59, 60, 61, 62, 66, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 41, [13, 90, 7], ⟨34, true, (25041/62500)⟩⟩, ⟨.polynomial 43, [13, 21, 77], ⟨14, true, (61053/125000)⟩⟩, ⟨.polynomial 102, [10, 22, 18], ⟨15, true, (401729/1000000)⟩⟩, ⟨.polynomial 103, [23, 91, 75], ⟨19, true, (9699/31250)⟩⟩, ⟨.polynomial 103, [24, 69, 92], ⟨179, false, (162413/1000000)⟩⟩, ⟨.polynomial 46, [41, 30, 84], ⟨123, true, (394689/1000000)⟩⟩, ⟨.polynomial 121, [68, 91, 31], ⟨146, false, (526581/1000000)⟩⟩, ⟨.polynomial 47, [69, 25, 83], ⟨247, false, (134223/250000)⟩⟩]
def state31 : List Endpoint := [⟨247, false, (134223/250000)⟩, ⟨146, false, (526581/1000000)⟩, ⟨123, true, (394689/1000000)⟩, ⟨179, false, (162413/1000000)⟩, ⟨19, true, (9699/31250)⟩, ⟨15, true, (401729/1000000)⟩, ⟨14, true, (61053/125000)⟩, ⟨34, true, (25041/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [93, 92, 11], ⟨249, true, (90009/200000)⟩⟩, ⟨.polynomial 104, [49, 27, 25], ⟨125, true, (521071/1000000)⟩⟩, ⟨.polynomial 49, [35, 19, 52], ⟨128, true, (17433/40000)⟩⟩, ⟨.polynomial 51, [50, 20, 46], ⟨278, true, (369931/1000000)⟩⟩, ⟨.polynomial 52, [50, 29, 88], ⟨134, true, (547697/1000000)⟩⟩, ⟨.polynomial 54, [89, 24, 87], ⟨146, true, (415161/1000000)⟩⟩, ⟨.polynomial 55, [90, 24, 87], ⟨148, true, (520821/1000000)⟩⟩, ⟨.polynomial 105, [91, 45, 10], ⟨149, false, (464621/1000000)⟩⟩]
def state32 : List Endpoint := [⟨149, false, (464621/1000000)⟩, ⟨148, true, (520821/1000000)⟩, ⟨146, true, (415161/1000000)⟩, ⟨134, true, (547697/1000000)⟩, ⟨278, true, (369931/1000000)⟩, ⟨128, true, (17433/40000)⟩, ⟨125, true, (521071/1000000)⟩, ⟨249, true, (90009/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 122, [32, 57, 90], ⟨156, true, (196681/500000)⟩⟩, ⟨.polynomial 58, [90, 89, 22], ⟨189, true, (441221/1000000)⟩⟩, ⟨.polynomial 60, [14, 67], ⟨16, true, (179161/1000000)⟩⟩, ⟨.polynomial 62, [5, 71], ⟨168, true, (147387/1000000)⟩⟩, ⟨.polynomial 63, [5, 13], ⟨468, true, (63183/250000)⟩⟩, ⟨.polynomial 64, [3, 70], ⟨689, true, (31837/125000)⟩⟩, ⟨.polynomial 123, [32, 54], ⟨489, true, (93989/500000)⟩⟩, ⟨.polynomial 107, [20], ⟨13, true, (401729/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (401729/1000000)⟩, ⟨489, true, (93989/500000)⟩, ⟨689, true, (31837/125000)⟩, ⟨468, true, (63183/250000)⟩, ⟨168, true, (147387/1000000)⟩, ⟨16, true, (179161/1000000)⟩, ⟨189, true, (441221/1000000)⟩, ⟨156, true, (196681/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [11], ⟨145, false, (452303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [96, 32, 115, 38, 33, 62, 70], ⟨567, true, (199579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [97, 33, 116, 39, 114, 27, 26], ⟨679, true, (63949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [97, 106, 8, 40, 118, 110, 105], ⟨456, true, (3499/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [96, 104, 48, 40, 50, 105, 103], ⟨579, true, (102583/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [95, 9, 118, 10, 125, 23, 116], ⟨236, true, (67761/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [95, 102, 118, 50, 125, 59, 21], ⟨247, true, (220047/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [96, 103, 119, 51, 57, 21, 45], ⟨257, true, (132369/500000)⟩⟩]
def state34 : List Endpoint := [⟨257, true, (132369/500000)⟩, ⟨247, true, (220047/500000)⟩, ⟨236, true, (67761/500000)⟩, ⟨579, true, (102583/1000000)⟩, ⟨456, true, (3499/20000)⟩, ⟨679, true, (63949/500000)⟩, ⟨567, true, (199579/1000000)⟩, ⟨145, false, (452303/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [97, 104, 120, 52, 125, 57, 116], ⟨267, true, (4467/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [98, 105, 121, 53, 32, 20, 114], ⟨347, true, (72641/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [97, 113, 59, 4, 22, 68, 107], ⟨678, true, (9213/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [79, 66, 2, 5, 99, 78], ⟨346, false, (436429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [98, 22, 61, 121, 123, 118, 60], ⟨368, true, (100179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [99, 23, 62, 122, 51, 114, 112], ⟨569, true, (132351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [100, 114, 56, 7, 125, 120, 62], ⟨378, true, (63487/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 50, 6, 124, 133, 37, 59], ⟨16, true, (90341/500000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (90341/500000)⟩, ⟨378, true, (63487/500000)⟩, ⟨569, true, (132351/1000000)⟩, ⟨368, true, (100179/1000000)⟩, ⟨346, false, (436429/1000000)⟩, ⟨678, true, (9213/62500)⟩, ⟨347, true, (72641/200000)⟩, ⟨267, true, (4467/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (90341/500000)⟩, ⟨378, true, (63487/500000)⟩, ⟨569, true, (132351/1000000)⟩, ⟨368, true, (100179/1000000)⟩, ⟨346, false, (436429/1000000)⟩, ⟨678, true, (9213/62500)⟩, ⟨347, true, (72641/200000)⟩, ⟨267, true, (4467/40000)⟩, ⟨257, true, (132369/500000)⟩, ⟨247, true, (220047/500000)⟩, ⟨236, true, (67761/500000)⟩, ⟨579, true, (102583/1000000)⟩, ⟨456, true, (3499/20000)⟩, ⟨679, true, (63949/500000)⟩, ⟨567, true, (199579/1000000)⟩, ⟨145, false, (452303/1000000)⟩, ⟨13, true, (401729/1000000)⟩, ⟨489, true, (93989/500000)⟩, ⟨689, true, (31837/125000)⟩, ⟨468, true, (63183/250000)⟩, ⟨168, true, (147387/1000000)⟩, ⟨156, true, (196681/500000)⟩, ⟨149, false, (464621/1000000)⟩, ⟨148, true, (520821/1000000)⟩, ⟨146, true, (415161/1000000)⟩, ⟨134, true, (547697/1000000)⟩, ⟨128, true, (17433/40000)⟩, ⟨249, true, (90009/200000)⟩, ⟨247, false, (134223/250000)⟩, ⟨14, true, (61053/125000)⟩, ⟨69, true, (197167/1000000)⟩, ⟨234, true, (212903/1000000)⟩, ⟨279, true, (16569/100000)⟩, ⟨346, true, (214279/1000000)⟩, ⟨57, true, (171451/1000000)⟩, ⟨268, true, (61171/500000)⟩, ⟨478, true, (334821/1000000)⟩, ⟨467, true, (229161/1000000)⟩, ⟨47, true, (16941/62500)⟩, ⟨147, false, (45647/250000)⟩, ⟨127, true, (79477/500000)⟩, ⟨149, true, (199733/1000000)⟩, ⟨359, true, (161957/1000000)⟩, ⟨358, true, (53103/500000)⟩, ⟨138, true, (76949/500000)⟩, ⟨78, true, (362501/1000000)⟩, ⟨18, true, (410811/1000000)⟩, ⟨124, true, (708121/1000000)⟩, ⟨27, true, (125569/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨469, false, (520557054819/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 29, 31, 32, 38, 42, 44, 46, 47, 48, 49, 50, 51, 52, 55, 58, 59, 61, 63, 64, 67, 68, 69, 73, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [28, 37, 7, 90, 47, 40], ⟨126, true, (21853/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [29, 38, 8, 91, 68, 40], ⟨146, false, (519749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [30, 39, 9, 92, 53, 25, 80], ⟨168, false, (65397/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [64, 21, 92, 38, 51, 48, 96], ⟨67, true, (133523/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 83, 41, 85, 104, 103, 102], ⟨27, true, (126281/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [3, 84, 42, 86, 88, 26], ⟨157, true, (108167/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [63, 84, 42, 87, 35, 52], ⟨17, true, (15843/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [64, 85, 43, 88, 54, 33], ⟨127, true, (40309/250000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (40309/250000)⟩, ⟨17, true, (15843/125000)⟩, ⟨157, true, (108167/1000000)⟩, ⟨27, true, (126281/1000000)⟩, ⟨67, true, (133523/1000000)⟩, ⟨168, false, (65397/200000)⟩, ⟨146, false, (519749/1000000)⟩, ⟨126, true, (21853/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [65, 86, 44, 89, 96, 67, 51], ⟨357, false, (72777/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [66, 87, 45, 90, 34, 53], ⟨137, true, (98887/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [67, 88, 46, 91, 43, 94, 13], ⟨367, true, (22221/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [68, 89, 47, 92, 28, 64], ⟨789, false, (223639/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [66, 25, 89, 91, 34, 68], ⟨479, false, (49009/125000)⟩⟩, ⟨.polynomial 67, [20, 92], ⟨124, true, (28461/40000)⟩⟩, ⟨.polynomial 69, [52, 7, 95], ⟨14, true, (1227/2500)⟩⟩, ⟨.polynomial 72, [15, 109, 35], ⟨18, true, (421069/1000000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (421069/1000000)⟩, ⟨14, true, (1227/2500)⟩, ⟨124, true, (28461/40000)⟩, ⟨479, false, (49009/125000)⟩, ⟨789, false, (223639/500000)⟩, ⟨367, true, (22221/200000)⟩, ⟨137, true, (98887/1000000)⟩, ⟨357, false, (72777/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 73, [12, 110, 21], ⟨78, true, (373931/1000000)⟩⟩, ⟨.polynomial 74, [111, 47, 35], ⟨89, true, (544863/1000000)⟩⟩, ⟨.polynomial 75, [28, 17, 102], ⟨123, true, (201673/500000)⟩⟩, ⟨.polynomial 76, [29, 26, 8], ⟨237, true, (179151/500000)⟩⟩, ⟨.polynomial 124, [87, 12, 101], ⟨247, false, (53461/100000)⟩⟩, ⟨.polynomial 109, [29, 13, 15], ⟨125, true, (534141/1000000)⟩⟩, ⟨.polynomial 77, [21, 57, 42], ⟨128, true, (444553/1000000)⟩⟩, ⟨.polynomial 78, [15, 55, 100], ⟨129, true, (209963/500000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (209963/500000)⟩, ⟨128, true, (444553/1000000)⟩, ⟨125, true, (534141/1000000)⟩, ⟨247, false, (53461/100000)⟩, ⟨237, true, (179151/500000)⟩, ⟨123, true, (201673/500000)⟩, ⟨89, true, (544863/1000000)⟩, ⟨78, true, (373931/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 110, [31, 59, 29], ⟨278, true, (15257/40000)⟩⟩, ⟨.polynomial 1, [31, 15, 106], ⟨134, true, (138773/250000)⟩⟩, ⟨.polynomial 80, [20, 40, 105], ⟨156, true, (200373/500000)⟩⟩, ⟨.polynomial 81, [106, 104, 40], ⟨169, true, (156949/500000)⟩⟩, ⟨.polynomial 111, [128, 6, 127, 119, 95], ⟨25, true, (3387/15625)⟩⟩, ⟨.polynomial 82, [129, 5, 128, 56, 96], ⟨29, true, (201577/1000000)⟩⟩, ⟨.polynomial 84, [16, 37, 120, 22, 9], ⟨126, true, (176679/1000000)⟩⟩, ⟨.polynomial 8, [12, 118, 123, 5, 100], ⟨138, true, (39327/250000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (39327/250000)⟩, ⟨126, true, (176679/1000000)⟩, ⟨29, true, (201577/1000000)⟩, ⟨25, true, (3387/15625)⟩, ⟨169, true, (156949/500000)⟩, ⟨156, true, (200373/500000)⟩, ⟨134, true, (138773/250000)⟩, ⟨278, true, (15257/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 112, [120, 0, 119, 117, 92], ⟨358, true, (53407/500000)⟩⟩, ⟨.polynomial 113, [133, 74, 18, 60, 100], ⟨49, true, (43831/125000)⟩⟩, ⟨.polynomial 86, [65, 57, 20, 121, 94], ⟨248, true, (224449/1000000)⟩⟩, ⟨.polynomial 114, [132, 46, 69, 77, 26], ⟨59, true, (82689/500000)⟩⟩, ⟨.polynomial 10, [124, 116, 121, 118, 51], ⟨359, true, (83139/500000)⟩⟩, ⟨.polynomial 88, [22, 115, 21, 118, 94], ⟨17, true, (5141/40000)⟩⟩, ⟨.polynomial 89, [24, 118, 14, 121, 103], ⟨149, true, (202739/1000000)⟩⟩, ⟨.polynomial 16, [25, 117, 16, 120, 96], ⟨127, true, (81473/500000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (81473/500000)⟩, ⟨149, true, (202739/1000000)⟩, ⟨17, true, (5141/40000)⟩, ⟨359, true, (83139/500000)⟩, ⟨59, true, (82689/500000)⟩, ⟨248, true, (224449/1000000)⟩, ⟨49, true, (43831/125000)⟩, ⟨358, true, (53407/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, true, (81473/500000)⟩, ⟨149, true, (202739/1000000)⟩, ⟨17, true, (5141/40000)⟩, ⟨359, true, (83139/500000)⟩, ⟨59, true, (82689/500000)⟩, ⟨248, true, (224449/1000000)⟩, ⟨49, true, (43831/125000)⟩, ⟨358, true, (53407/500000)⟩, ⟨138, true, (39327/250000)⟩, ⟨126, true, (176679/1000000)⟩, ⟨29, true, (201577/1000000)⟩, ⟨25, true, (3387/15625)⟩, ⟨169, true, (156949/500000)⟩, ⟨156, true, (200373/500000)⟩, ⟨134, true, (138773/250000)⟩, ⟨278, true, (15257/40000)⟩, ⟨129, true, (209963/500000)⟩, ⟨128, true, (444553/1000000)⟩, ⟨125, true, (534141/1000000)⟩, ⟨237, true, (179151/500000)⟩, ⟨89, true, (544863/1000000)⟩, ⟨78, true, (373931/1000000)⟩, ⟨14, true, (1227/2500)⟩, ⟨124, true, (28461/40000)⟩, ⟨479, false, (49009/125000)⟩, ⟨789, false, (223639/500000)⟩, ⟨367, true, (22221/200000)⟩, ⟨27, true, (126281/1000000)⟩, ⟨67, true, (133523/1000000)⟩, ⟨168, false, (65397/200000)⟩, ⟨146, false, (519749/1000000)⟩, ⟨16, true, (90341/500000)⟩, ⟨378, true, (63487/500000)⟩, ⟨569, true, (132351/1000000)⟩, ⟨368, true, (100179/1000000)⟩, ⟨346, false, (436429/1000000)⟩, ⟨678, true, (9213/62500)⟩, ⟨347, true, (72641/200000)⟩, ⟨267, true, (4467/40000)⟩, ⟨257, true, (132369/500000)⟩, ⟨247, true, (220047/500000)⟩, ⟨236, true, (67761/500000)⟩, ⟨579, true, (102583/1000000)⟩, ⟨456, true, (3499/20000)⟩, ⟨567, true, (199579/1000000)⟩, ⟨13, true, (401729/1000000)⟩, ⟨468, true, (63183/250000)⟩, ⟨149, false, (464621/1000000)⟩, ⟨148, true, (520821/1000000)⟩, ⟨146, true, (415161/1000000)⟩, ⟨249, true, (90009/200000)⟩, ⟨69, true, (197167/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 59, 62, 63, 64, 67, 70, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 115, [14, 80, 8, 83, 59], ⟨137, true, (10041/100000)⟩⟩, ⟨.polynomial 116, [86, 82, 84, 14, 31], ⟨157, true, (6843/62500)⟩⟩, ⟨.polynomial 125, [88, 48, 36, 51, 37], ⟨168, true, (4661/31250)⟩⟩, ⟨.polynomial 117, [69, 58, 43, 83, 18], ⟨147, false, (4227/25000)⟩⟩, ⟨.polynomial 126, [98, 52, 21, 93, 72], ⟨138, true, (158391/1000000)⟩⟩, ⟨.polynomial 91, [55, 87, 21, 89, 52], ⟨259, true, (21767/125000)⟩⟩, ⟨.polynomial 118, [25, 102, 38, 106, 100, 34, 70], ⟨36, true, (19181/200000)⟩⟩, ⟨.polynomial 92, [30, 102, 8, 34, 57, 9, 72], ⟨47, true, (69269/250000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (69269/250000)⟩, ⟨36, true, (19181/200000)⟩, ⟨259, true, (21767/125000)⟩, ⟨138, true, (158391/1000000)⟩, ⟨147, false, (4227/25000)⟩, ⟨168, true, (4661/31250)⟩, ⟨157, true, (6843/62500)⟩, ⟨137, true, (10041/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 27, [57, 103, 89, 14, 91, 59, 80], ⟨467, true, (235811/1000000)⟩⟩, ⟨.polynomial 28, [92, 29, 89, 15, 57, 104, 81], ⟨478, true, (86707/250000)⟩⟩, ⟨.polynomial 127, [108, 19, 53, 111, 107, 28, 79], ⟨56, true, (18247/125000)⟩⟩, ⟨.polynomial 94, [59, 52, 6, 103, 100, 20, 73], ⟨268, true, (64489/500000)⟩⟩, ⟨.polynomial 95, [54, 57, 107, 99, 16, 11, 72], ⟨57, true, (21999/125000)⟩⟩, ⟨.polynomial 96, [36, 47, 61, 54, 18, 99, 67], ⟨346, true, (44613/200000)⟩⟩, ⟨.polynomial 99, [41, 15, 109, 37, 24, 97, 89], ⟨279, true, (67/400)⟩⟩, ⟨.polynomial 101, [36, 16, 35, 98, 110, 63, 90], ⟨789, true, (2651/10000)⟩⟩]
def state42 : List Endpoint := [⟨789, true, (2651/10000)⟩, ⟨279, true, (67/400)⟩, ⟨346, true, (44613/200000)⟩, ⟨57, true, (21999/125000)⟩, ⟨268, true, (64489/500000)⟩, ⟨56, true, (18247/125000)⟩, ⟨478, true, (86707/250000)⟩, ⟨467, true, (235811/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 119, [105, 25, 21, 102, 110, 65, 45], ⟨234, true, (116083/500000)⟩⟩, ⟨.polynomial 34, [109, 96, 108, 100, 67, 98, 83], ⟨469, true, (53173/200000)⟩⟩, ⟨.polynomial 120, [120, 30, 40, 109, 119, 0, 87], ⟨69, true, (8009/40000)⟩⟩, ⟨.polynomial 39, [118, 98, 106, 114, 64, 61, 93], ⟨379, true, (14591/50000)⟩⟩, ⟨.polynomial 40, [113, 99, 105, 5, 43, 62, 87], ⟨479, true, (85323/500000)⟩⟩, ⟨.polynomial 41, [14, 118, 7], ⟨34, true, (41197/100000)⟩⟩, ⟨.polynomial 43, [14, 24, 105], ⟨14, true, (498601/1000000)⟩⟩, ⟨.polynomial 102, [10, 25, 21], ⟨15, true, (82801/200000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (82801/200000)⟩, ⟨14, true, (498601/1000000)⟩, ⟨34, true, (41197/100000)⟩, ⟨479, true, (85323/500000)⟩, ⟨379, true, (14591/50000)⟩, ⟨69, true, (8009/40000)⟩, ⟨469, true, (53173/200000)⟩, ⟨234, true, (116083/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [55, 120, 21], ⟨18, true, (211417/500000)⟩⟩, ⟨.polynomial 103, [27, 120, 104], ⟨19, true, (12581/40000)⟩⟩, ⟨.polynomial 103, [28, 98, 121], ⟨179, false, (9891/62500)⟩⟩, ⟨.polynomial 46, [68, 36, 113], ⟨123, true, (405201/1000000)⟩⟩, ⟨.polynomial 121, [97, 120, 37], ⟨146, false, (519167/1000000)⟩⟩, ⟨.polynomial 47, [98, 29, 112], ⟨247, false, (5329/10000)⟩⟩, ⟨.polynomial 48, [122, 121, 12], ⟨249, true, (90373/200000)⟩⟩, ⟨.polynomial 104, [70, 31, 29], ⟨125, true, (134293/250000)⟩⟩]
def state44 : List Endpoint := [⟨125, true, (134293/250000)⟩, ⟨249, true, (90373/200000)⟩, ⟨247, false, (5329/10000)⟩, ⟨146, false, (519167/1000000)⟩, ⟨123, true, (405201/1000000)⟩, ⟨179, false, (9891/62500)⟩, ⟨19, true, (12581/40000)⟩, ⟨18, true, (211417/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨125, true, (134293/250000)⟩, ⟨249, true, (90373/200000)⟩, ⟨247, false, (5329/10000)⟩, ⟨146, false, (519167/1000000)⟩, ⟨123, true, (405201/1000000)⟩, ⟨179, false, (9891/62500)⟩, ⟨19, true, (12581/40000)⟩, ⟨18, true, (211417/500000)⟩, ⟨15, true, (82801/200000)⟩, ⟨14, true, (498601/1000000)⟩, ⟨34, true, (41197/100000)⟩, ⟨479, true, (85323/500000)⟩, ⟨379, true, (14591/50000)⟩, ⟨69, true, (8009/40000)⟩, ⟨234, true, (116083/500000)⟩, ⟨789, true, (2651/10000)⟩, ⟨279, true, (67/400)⟩, ⟨346, true, (44613/200000)⟩, ⟨57, true, (21999/125000)⟩, ⟨268, true, (64489/500000)⟩, ⟨56, true, (18247/125000)⟩, ⟨478, true, (86707/250000)⟩, ⟨467, true, (235811/1000000)⟩, ⟨47, true, (69269/250000)⟩, ⟨36, true, (19181/200000)⟩, ⟨259, true, (21767/125000)⟩, ⟨138, true, (158391/1000000)⟩, ⟨147, false, (4227/25000)⟩, ⟨168, true, (4661/31250)⟩, ⟨157, true, (6843/62500)⟩, ⟨137, true, (10041/100000)⟩, ⟨127, true, (81473/500000)⟩, ⟨149, true, (202739/1000000)⟩, ⟨17, true, (5141/40000)⟩, ⟨359, true, (83139/500000)⟩, ⟨59, true, (82689/500000)⟩, ⟨358, true, (53407/500000)⟩, ⟨126, true, (176679/1000000)⟩, ⟨25, true, (3387/15625)⟩, ⟨169, true, (156949/500000)⟩, ⟨78, true, (373931/1000000)⟩, ⟨124, true, (28461/40000)⟩, ⟨479, false, (49009/125000)⟩, ⟨789, false, (223639/500000)⟩, ⟨367, true, (22221/200000)⟩, ⟨27, true, (126281/1000000)⟩, ⟨378, true, (63487/500000)⟩, ⟨569, true, (132351/1000000)⟩, ⟨678, true, (9213/62500)⟩, ⟨347, true, (72641/200000)⟩, ⟨267, true, (4467/40000)⟩, ⟨567, true, (199579/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨34, false, (3607437067/5000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 43, 44, 53, 55, 56, 57, 58, 59, 64, 65, 68, 69, 70, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [37, 19, 28], ⟨128, true, (454809/1000000)⟩⟩, ⟨.polynomial 51, [51, 20, 49], ⟨278, true, (388061/1000000)⟩⟩, ⟨.polynomial 52, [51, 32, 85], ⟨134, true, (111323/200000)⟩⟩, ⟨.polynomial 54, [86, 25, 84], ⟨146, true, (421811/1000000)⟩⟩, ⟨.polynomial 55, [87, 25, 84], ⟨148, true, (133207/250000)⟩⟩, ⟨.polynomial 105, [88, 47, 10], ⟨149, false, (28583/62500)⟩⟩, ⟨.polynomial 122, [35, 57, 87], ⟨156, true, (402067/1000000)⟩⟩, ⟨.polynomial 58, [87, 86, 22], ⟨189, true, (4511/10000)⟩⟩]
def state45 : List Endpoint := [⟨189, true, (4511/10000)⟩, ⟨156, true, (402067/1000000)⟩, ⟨149, false, (28583/62500)⟩, ⟨148, true, (133207/250000)⟩, ⟨146, true, (421811/1000000)⟩, ⟨134, true, (111323/200000)⟩, ⟨278, true, (388061/1000000)⟩, ⟨128, true, (454809/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [14, 65], ⟨16, true, (181561/1000000)⟩⟩, ⟨.polynomial 62, [5, 68], ⟨168, true, (37437/250000)⟩⟩, ⟨.polynomial 63, [5, 13], ⟨468, true, (13121/50000)⟩⟩, ⟨.polynomial 64, [3, 68], ⟨689, true, (260399/1000000)⟩⟩, ⟨.polynomial 123, [33, 55], ⟨489, true, (195187/1000000)⟩⟩, ⟨.polynomial 107, [21], ⟨13, true, (82801/200000)⟩⟩, ⟨.polynomial 65, [11], ⟨145, false, (88677/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 7,9, true⟩, [93, 32, 112, 39, 110, 27, 26], ⟨679, true, (128949/1000000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (128949/1000000)⟩, ⟨145, false, (88677/200000)⟩, ⟨13, true, (82801/200000)⟩, ⟨489, true, (195187/1000000)⟩, ⟨689, true, (260399/1000000)⟩, ⟨468, true, (13121/50000)⟩, ⟨168, true, (37437/250000)⟩, ⟨16, true, (181561/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [93, 102, 7, 40, 114, 106, 101], ⟨456, true, (5477/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [92, 100, 50, 40, 52, 101, 99], ⟨579, true, (103201/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [91, 8, 114, 9, 121, 22, 112], ⟨236, true, (137003/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [91, 98, 114, 52, 121, 60, 20], ⟨247, true, (55427/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [92, 99, 115, 53, 58, 20, 45], ⟨257, true, (10939/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [93, 100, 116, 54, 121, 58, 112], ⟨267, true, (113491/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [94, 101, 117, 55, 32, 19, 110], ⟨347, true, (368159/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [95, 102, 118, 56, 43, 16, 70], ⟨567, true, (100867/500000)⟩⟩]
def state47 : List Endpoint := [⟨567, true, (100867/500000)⟩, ⟨347, true, (368159/1000000)⟩, ⟨267, true, (113491/1000000)⟩, ⟨257, true, (10939/40000)⟩, ⟨247, true, (55427/125000)⟩, ⟨236, true, (137003/1000000)⟩, ⟨579, true, (103201/1000000)⟩, ⟨456, true, (5477/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [94, 110, 61, 5, 22, 70, 104], ⟨678, true, (152021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [78, 69, 3, 6, 96, 77], ⟨346, false, (434331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [95, 22, 63, 118, 120, 115, 52], ⟨368, true, (100709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [96, 23, 64, 119, 52, 111, 109], ⟨569, true, (2131/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [97, 111, 59, 8, 122, 117, 54], ⟨378, true, (32439/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 51, 7, 121, 130, 38, 62], ⟨16, true, (9279/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [32, 52, 8, 122, 71, 61], ⟨126, true, (179969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [33, 53, 9, 123, 100, 58], ⟨146, false, (512687/1000000)⟩⟩]
def state48 : List Endpoint := [⟨146, false, (512687/1000000)⟩, ⟨126, true, (179969/1000000)⟩, ⟨16, true, (9279/50000)⟩, ⟨378, true, (32439/250000)⟩, ⟨569, true, (2131/15625)⟩, ⟨368, true, (100709/1000000)⟩, ⟨346, false, (434331/1000000)⟩, ⟨678, true, (152021/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨146, false, (512687/1000000)⟩, ⟨126, true, (179969/1000000)⟩, ⟨16, true, (9279/50000)⟩, ⟨378, true, (32439/250000)⟩, ⟨569, true, (2131/15625)⟩, ⟨368, true, (100709/1000000)⟩, ⟨346, false, (434331/1000000)⟩, ⟨678, true, (152021/1000000)⟩, ⟨567, true, (100867/500000)⟩, ⟨347, true, (368159/1000000)⟩, ⟨267, true, (113491/1000000)⟩, ⟨257, true, (10939/40000)⟩, ⟨247, true, (55427/125000)⟩, ⟨236, true, (137003/1000000)⟩, ⟨579, true, (103201/1000000)⟩, ⟨456, true, (5477/31250)⟩, ⟨679, true, (128949/1000000)⟩, ⟨145, false, (88677/200000)⟩, ⟨13, true, (82801/200000)⟩, ⟨489, true, (195187/1000000)⟩, ⟨689, true, (260399/1000000)⟩, ⟨468, true, (13121/50000)⟩, ⟨168, true, (37437/250000)⟩, ⟨156, true, (402067/1000000)⟩, ⟨149, false, (28583/62500)⟩, ⟨148, true, (133207/250000)⟩, ⟨146, true, (421811/1000000)⟩, ⟨134, true, (111323/200000)⟩, ⟨128, true, (454809/1000000)⟩, ⟨249, true, (90373/200000)⟩, ⟨247, false, (5329/10000)⟩, ⟨18, true, (211417/500000)⟩, ⟨14, true, (498601/1000000)⟩, ⟨69, true, (8009/40000)⟩, ⟨234, true, (116083/500000)⟩, ⟨789, true, (2651/10000)⟩, ⟨279, true, (67/400)⟩, ⟨346, true, (44613/200000)⟩, ⟨57, true, (21999/125000)⟩, ⟨268, true, (64489/500000)⟩, ⟨478, true, (86707/250000)⟩, ⟨467, true, (235811/1000000)⟩, ⟨47, true, (69269/250000)⟩, ⟨138, true, (158391/1000000)⟩, ⟨149, true, (202739/1000000)⟩, ⟨359, true, (83139/500000)⟩, ⟨358, true, (53407/500000)⟩, ⟨169, true, (156949/500000)⟩, ⟨78, true, (373931/1000000)⟩, ⟨124, true, (28461/40000)⟩, ⟨27, true, (126281/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨489, false, (421232033213/1000000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 33, 34, 39, 41, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 58, 64, 66, 68, 71, 72, 73, 77, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [30, 41, 10, 89, 53, 25, 77], ⟨168, false, (9911/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [63, 21, 89, 40, 51, 49, 93], ⟨67, true, (27053/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 80, 43, 82, 101, 100, 99], ⟨27, true, (126739/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [3, 81, 44, 83, 85, 26], ⟨157, true, (27809/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [4, 82, 45, 84, 48, 51], ⟨179, true, (23429/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [63, 82, 45, 85, 37, 36], ⟨17, true, (129873/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [64, 83, 46, 86, 55, 34], ⟨127, true, (164391/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [65, 84, 47, 87, 94, 67, 53], ⟨357, false, (58213/100000)⟩⟩]
def state49 : List Endpoint := [⟨357, false, (58213/100000)⟩, ⟨127, true, (164391/1000000)⟩, ⟨17, true, (129873/1000000)⟩, ⟨179, true, (23429/250000)⟩, ⟨157, true, (27809/250000)⟩, ⟨27, true, (126739/1000000)⟩, ⟨67, true, (27053/200000)⟩, ⟨168, false, (9911/31250)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [66, 85, 48, 88, 35, 51], ⟨137, true, (50389/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [67, 86, 49, 89, 46, 92, 14], ⟨367, true, (56209/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [68, 87, 50, 90, 29, 65], ⟨789, false, (223131/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,9, true⟩, [66, 46, 6, 88, 35, 68], ⟨479, false, (77547/200000)⟩⟩, ⟨.polynomial 67, [22, 90], ⟨124, true, (713341/1000000)⟩⟩, ⟨.polynomial 69, [55, 7, 93], ⟨14, true, (499949/1000000)⟩⟩, ⟨.polynomial 72, [16, 107, 36], ⟨18, true, (53541/125000)⟩⟩, ⟨.polynomial 73, [13, 108, 22], ⟨78, true, (190143/500000)⟩⟩]
def state50 : List Endpoint := [⟨78, true, (190143/500000)⟩, ⟨18, true, (53541/125000)⟩, ⟨14, true, (499949/1000000)⟩, ⟨124, true, (713341/1000000)⟩, ⟨479, false, (77547/200000)⟩, ⟨789, false, (223131/500000)⟩, ⟨367, true, (56209/500000)⟩, ⟨137, true, (50389/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [109, 49, 36], ⟨89, true, (69203/125000)⟩⟩, ⟨.polynomial 75, [30, 18, 100], ⟨123, true, (102493/250000)⟩⟩, ⟨.polynomial 76, [31, 28, 8], ⟨237, true, (11341/31250)⟩⟩, ⟨.polynomial 124, [87, 12, 99], ⟨247, false, (106291/200000)⟩⟩, ⟨.polynomial 128, [0, 109, 30], ⟨467, false, (81241/250000)⟩⟩, ⟨.polynomial 109, [32, 14, 17], ⟨125, true, (274551/500000)⟩⟩, ⟨.polynomial 77, [23, 61, 44], ⟨128, true, (91739/200000)⟩⟩, ⟨.polynomial 78, [16, 59, 18], ⟨129, true, (425607/1000000)⟩⟩]
def state51 : List Endpoint := [⟨129, true, (425607/1000000)⟩, ⟨128, true, (91739/200000)⟩, ⟨125, true, (274551/500000)⟩, ⟨467, false, (81241/250000)⟩, ⟨247, false, (106291/200000)⟩, ⟨237, true, (11341/31250)⟩, ⟨123, true, (102493/250000)⟩, ⟨89, true, (69203/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 110, [34, 63, 31], ⟨278, true, (39449/100000)⟩⟩, ⟨.polynomial 129, [64, 113, 45], ⟨289, true, (482377/1000000)⟩⟩, ⟨.polynomial 1, [35, 17, 106], ⟨134, true, (561937/1000000)⟩⟩, ⟨.polynomial 80, [23, 35, 105], ⟨156, true, (40597/100000)⟩⟩, ⟨.polynomial 81, [106, 23, 44], ⟨169, true, (63133/200000)⟩⟩, ⟨.polynomial 111, [128, 7, 127, 119, 97], ⟨25, true, (11103/50000)⟩⟩, ⟨.polynomial 82, [129, 6, 128, 59, 98], ⟨29, true, (203801/1000000)⟩⟩, ⟨.polynomial 84, [18, 41, 120, 24, 11], ⟨126, true, (181099/1000000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (181099/1000000)⟩, ⟨29, true, (203801/1000000)⟩, ⟨25, true, (11103/50000)⟩, ⟨169, true, (63133/200000)⟩, ⟨156, true, (40597/100000)⟩, ⟨134, true, (561937/1000000)⟩, ⟨289, true, (482377/1000000)⟩, ⟨278, true, (39449/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 8, [14, 118, 123, 5, 102], ⟨138, true, (159519/1000000)⟩⟩, ⟨.polynomial 112, [120, 0, 119, 117, 94], ⟨358, true, (107209/1000000)⟩⟩, ⟨.polynomial 113, [133, 78, 20, 63, 102], ⟨49, true, (89521/250000)⟩⟩, ⟨.polynomial 86, [69, 60, 22, 121, 96], ⟨248, true, (48183/200000)⟩⟩, ⟨.polynomial 114, [132, 50, 74, 81, 28], ⟨59, true, (84341/500000)⟩⟩, ⟨.polynomial 10, [124, 116, 121, 118, 54], ⟨359, true, (169623/1000000)⟩⟩, ⟨.polynomial 88, [24, 115, 23, 118, 96], ⟨17, true, (65419/500000)⟩⟩, ⟨.polynomial 89, [26, 118, 15, 121, 105], ⟨149, true, (204531/1000000)⟩⟩]
def state53 : List Endpoint := [⟨149, true, (204531/1000000)⟩, ⟨17, true, (65419/500000)⟩, ⟨359, true, (169623/1000000)⟩, ⟨59, true, (84341/500000)⟩, ⟨248, true, (48183/200000)⟩, ⟨49, true, (89521/250000)⟩, ⟨358, true, (107209/1000000)⟩, ⟨138, true, (159519/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨149, true, (204531/1000000)⟩, ⟨17, true, (65419/500000)⟩, ⟨359, true, (169623/1000000)⟩, ⟨59, true, (84341/500000)⟩, ⟨248, true, (48183/200000)⟩, ⟨49, true, (89521/250000)⟩, ⟨358, true, (107209/1000000)⟩, ⟨138, true, (159519/1000000)⟩, ⟨126, true, (181099/1000000)⟩, ⟨29, true, (203801/1000000)⟩, ⟨25, true, (11103/50000)⟩, ⟨169, true, (63133/200000)⟩, ⟨156, true, (40597/100000)⟩, ⟨134, true, (561937/1000000)⟩, ⟨289, true, (482377/1000000)⟩, ⟨278, true, (39449/100000)⟩, ⟨129, true, (425607/1000000)⟩, ⟨128, true, (91739/200000)⟩, ⟨125, true, (274551/500000)⟩, ⟨467, false, (81241/250000)⟩, ⟨237, true, (11341/31250)⟩, ⟨89, true, (69203/125000)⟩, ⟨78, true, (190143/500000)⟩, ⟨14, true, (499949/1000000)⟩, ⟨124, true, (713341/1000000)⟩, ⟨479, false, (77547/200000)⟩, ⟨789, false, (223131/500000)⟩, ⟨367, true, (56209/500000)⟩, ⟨27, true, (126739/1000000)⟩, ⟨67, true, (27053/200000)⟩, ⟨168, false, (9911/31250)⟩, ⟨146, false, (512687/1000000)⟩, ⟨16, true, (9279/50000)⟩, ⟨378, true, (32439/250000)⟩, ⟨569, true, (2131/15625)⟩, ⟨368, true, (100709/1000000)⟩, ⟨346, false, (434331/1000000)⟩, ⟨678, true, (152021/1000000)⟩, ⟨567, true, (100867/500000)⟩, ⟨347, true, (368159/1000000)⟩, ⟨267, true, (113491/1000000)⟩, ⟨257, true, (10939/40000)⟩, ⟨247, true, (55427/125000)⟩, ⟨236, true, (137003/1000000)⟩, ⟨579, true, (103201/1000000)⟩, ⟨456, true, (5477/31250)⟩, ⟨13, true, (82801/200000)⟩, ⟨468, true, (13121/50000)⟩, ⟨149, false, (28583/62500)⟩, ⟨148, true, (133207/250000)⟩, ⟨146, true, (421811/1000000)⟩, ⟨249, true, (90373/200000)⟩, ⟨69, true, (8009/40000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 30, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 61, 64, 65, 66, 69, 73, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 16, [24, 78, 17, 81, 59], ⟨127, true, (33039/200000)⟩⟩, ⟨.polynomial 115, [14, 79, 8, 82, 60], ⟨137, true, (101687/1000000)⟩⟩, ⟨.polynomial 116, [85, 81, 83, 14, 33], ⟨157, true, (13993/125000)⟩⟩, ⟨.polynomial 130, [84, 14, 3, 82, 34], ⟨179, true, (47181/500000)⟩⟩, ⟨.polynomial 131, [94, 41, 44, 51, 23], ⟨268, true, (67577/500000)⟩⟩, ⟨.polynomial 125, [89, 52, 40, 55, 41], ⟨168, true, (30799/200000)⟩⟩, ⟨.polynomial 117, [72, 62, 48, 84, 21], ⟨147, false, (81349/500000)⟩⟩, ⟨.polynomial 126, [99, 56, 24, 94, 75], ⟨138, true, (81341/500000)⟩⟩]
def state54 : List Endpoint := [⟨138, true, (81341/500000)⟩, ⟨147, false, (81349/500000)⟩, ⟨168, true, (30799/200000)⟩, ⟨268, true, (67577/500000)⟩, ⟨179, true, (47181/500000)⟩, ⟨157, true, (13993/125000)⟩, ⟨137, true, (101687/1000000)⟩, ⟨127, true, (33039/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 91, [59, 88, 24, 90, 56], ⟨259, true, (89219/500000)⟩⟩, ⟨.polynomial 118, [29, 103, 42, 107, 101, 38, 73], ⟨36, true, (2433/25000)⟩⟩, ⟨.polynomial 92, [34, 103, 10, 38, 61, 11, 75], ⟨47, true, (5607/20000)⟩⟩, ⟨.polynomial 27, [61, 104, 90, 16, 92, 63, 83], ⟨467, true, (240009/1000000)⟩⟩, ⟨.polynomial 28, [93, 33, 90, 17, 61, 105, 84], ⟨478, true, (70747/200000)⟩⟩, ⟨.polynomial 127, [109, 21, 58, 112, 108, 31, 82], ⟨56, true, (149337/1000000)⟩⟩, ⟨.polynomial 95, [58, 60, 107, 99, 17, 12, 74], ⟨57, true, (89509/500000)⟩⟩, ⟨.polynomial 96, [39, 50, 64, 58, 19, 99, 70], ⟨346, true, (57311/250000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (57311/250000)⟩, ⟨57, true, (89509/500000)⟩, ⟨56, true, (149337/1000000)⟩, ⟨478, true, (70747/200000)⟩, ⟨467, true, (240009/1000000)⟩, ⟨47, true, (5607/20000)⟩, ⟨36, true, (2433/25000)⟩, ⟨259, true, (89219/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 99, [44, 16, 109, 40, 25, 97, 91], ⟨279, true, (33711/200000)⟩⟩, ⟨.polynomial 132, [57, 17, 0, 67, 106, 98, 86], ⟨679, true, (130519/1000000)⟩⟩, ⟨.polynomial 133, [33, 18, 32, 99, 1, 67, 87], ⟨789, true, (136501/500000)⟩⟩, ⟨.polynomial 119, [106, 27, 23, 103, 111, 69, 49], ⟨234, true, (123719/500000)⟩⟩, ⟨.polynomial 34, [110, 16, 109, 101, 71, 99, 86], ⟨469, true, (53439/200000)⟩⟩, ⟨.polynomial 120, [121, 32, 44, 110, 120, 0, 90], ⟨69, true, (101043/500000)⟩⟩, ⟨.polynomial 41, [12, 117, 6], ⟨34, true, (104891/250000)⟩⟩, ⟨.polynomial 43, [12, 24, 104], ⟨14, true, (126047/250000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (126047/250000)⟩, ⟨34, true, (104891/250000)⟩, ⟨69, true, (101043/500000)⟩, ⟨469, true, (53439/200000)⟩, ⟨234, true, (123719/500000)⟩, ⟨789, true, (136501/500000)⟩, ⟨679, true, (130519/1000000)⟩, ⟨279, true, (33711/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 102, [9, 25, 21], ⟨15, true, (2109/5000)⟩⟩, ⟨.polynomial 45, [57, 119, 19], ⟨18, true, (17303/40000)⟩⟩, ⟨.polynomial 103, [27, 98, 119], ⟨179, false, (155943/1000000)⟩⟩, ⟨.polynomial 46, [70, 35, 111], ⟨123, true, (205551/500000)⟩⟩, ⟨.polynomial 47, [97, 27, 109], ⟨247, false, (530651/1000000)⟩⟩, ⟨.polynomial 134, [119, 69, 17], ⟨247, true, (893/2000)⟩⟩, ⟨.polynomial 48, [120, 119, 9], ⟨249, true, (90639/200000)⟩⟩, ⟨.polynomial 104, [72, 30, 28], ⟨125, true, (275307/500000)⟩⟩]
def state57 : List Endpoint := [⟨125, true, (275307/500000)⟩, ⟨249, true, (90639/200000)⟩, ⟨247, true, (893/2000)⟩, ⟨247, false, (530651/1000000)⟩, ⟨123, true, (205551/500000)⟩, ⟨179, false, (155943/1000000)⟩, ⟨18, true, (17303/40000)⟩, ⟨15, true, (2109/5000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨125, true, (275307/500000)⟩, ⟨249, true, (90639/200000)⟩, ⟨247, true, (893/2000)⟩, ⟨247, false, (530651/1000000)⟩, ⟨123, true, (205551/500000)⟩, ⟨179, false, (155943/1000000)⟩, ⟨18, true, (17303/40000)⟩, ⟨15, true, (2109/5000)⟩, ⟨14, true, (126047/250000)⟩, ⟨34, true, (104891/250000)⟩, ⟨69, true, (101043/500000)⟩, ⟨234, true, (123719/500000)⟩, ⟨789, true, (136501/500000)⟩, ⟨679, true, (130519/1000000)⟩, ⟨279, true, (33711/200000)⟩, ⟨346, true, (57311/250000)⟩, ⟨57, true, (89509/500000)⟩, ⟨56, true, (149337/1000000)⟩, ⟨478, true, (70747/200000)⟩, ⟨467, true, (240009/1000000)⟩, ⟨47, true, (5607/20000)⟩, ⟨36, true, (2433/25000)⟩, ⟨259, true, (89219/500000)⟩, ⟨138, true, (81341/500000)⟩, ⟨147, false, (81349/500000)⟩, ⟨168, true, (30799/200000)⟩, ⟨268, true, (67577/500000)⟩, ⟨179, true, (47181/500000)⟩, ⟨157, true, (13993/125000)⟩, ⟨137, true, (101687/1000000)⟩, ⟨127, true, (33039/200000)⟩, ⟨149, true, (204531/1000000)⟩, ⟨17, true, (65419/500000)⟩, ⟨359, true, (169623/1000000)⟩, ⟨59, true, (84341/500000)⟩, ⟨358, true, (107209/1000000)⟩, ⟨126, true, (181099/1000000)⟩, ⟨25, true, (11103/50000)⟩, ⟨78, true, (190143/500000)⟩, ⟨124, true, (713341/1000000)⟩, ⟨479, false, (77547/200000)⟩, ⟨789, false, (223131/500000)⟩, ⟨367, true, (56209/500000)⟩, ⟨27, true, (126739/1000000)⟩, ⟨146, false, (512687/1000000)⟩, ⟨16, true, (9279/50000)⟩, ⟨378, true, (32439/250000)⟩, ⟨569, true, (2131/15625)⟩, ⟨678, true, (152021/1000000)⟩, ⟨567, true, (100867/500000)⟩, ⟨347, true, (368159/1000000)⟩, ⟨267, true, (113491/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨169, false, (297322092061/687500000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨13, false, (14173614901/25000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 40, 42, 54, 56, 57, 58, 59, 60, 63, 64, 65, 66, 69, 70, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [36, 26, 25], ⟨128, true, (58781/125000)⟩⟩, ⟨.polynomial 51, [52, 27, 49], ⟨278, true, (200333/500000)⟩⟩, ⟨.polynomial 52, [52, 31, 82], ⟨134, true, (281423/500000)⟩⟩, ⟨.polynomial 54, [83, 22, 81], ⟨146, true, (426009/1000000)⟩⟩, ⟨.polynomial 55, [84, 22, 81], ⟨148, true, (107947/200000)⟩⟩, ⟨.polynomial 105, [85, 45, 10], ⟨149, false, (225339/500000)⟩⟩, ⟨.polynomial 122, [34, 55, 84], ⟨156, true, (203339/500000)⟩⟩, ⟨.polynomial 57, [85, 34, 20], ⟨169, true, (317881/1000000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (317881/1000000)⟩, ⟨156, true, (203339/500000)⟩, ⟨149, false, (225339/500000)⟩, ⟨148, true, (107947/200000)⟩, ⟨146, true, (426009/1000000)⟩, ⟨134, true, (281423/500000)⟩, ⟨278, true, (200333/500000)⟩, ⟨128, true, (58781/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 58, [85, 35, 20], ⟨189, true, (115091/250000)⟩⟩, ⟨.polynomial 63, [4, 53], ⟨468, true, (269241/1000000)⟩⟩, ⟨.polynomial 64, [1, 67], ⟨689, true, (265747/1000000)⟩⟩, ⟨.polynomial 123, [29, 52], ⟨489, true, (7977/40000)⟩⟩, ⟨.polynomial 107, [19], ⟨13, true, (2109/5000)⟩⟩, ⟨.polynomial 65, [10], ⟨145, false, (218577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [90, 97, 59, 35, 109, 101, 96], ⟨456, true, (2193/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [89, 95, 47, 35, 49, 96, 94], ⟨579, true, (103667/1000000)⟩⟩]
def state59 : List Endpoint := [⟨579, true, (103667/1000000)⟩, ⟨456, true, (2193/12500)⟩, ⟨145, false, (218577/500000)⟩, ⟨13, true, (2109/5000)⟩, ⟨489, true, (7977/40000)⟩, ⟨689, true, (265747/1000000)⟩, ⟨468, true, (269241/1000000)⟩, ⟨189, true, (115091/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [88, 41, 109, 61, 116, 20, 107], ⟨236, true, (27567/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [88, 44, 109, 49, 54, 17, 39], ⟨257, true, (140207/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [89, 45, 110, 50, 115, 54, 106], ⟨267, true, (114573/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [90, 46, 111, 51, 28, 16, 104], ⟨347, true, (372129/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [91, 47, 112, 52, 37, 13, 67], ⟨567, true, (205791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [90, 104, 57, 4, 19, 67, 98], ⟨678, true, (38811/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [75, 64, 3, 5, 92, 74], ⟨346, false, (216541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 19, 59, 112, 114, 109, 46], ⟨368, true, (20243/200000)⟩⟩]
def state60 : List Endpoint := [⟨368, true, (20243/200000)⟩, ⟨346, false, (216541/500000)⟩, ⟨678, true, (38811/250000)⟩, ⟨567, true, (205791/1000000)⟩, ⟨347, true, (372129/1000000)⟩, ⟨267, true, (114573/1000000)⟩, ⟨257, true, (140207/500000)⟩, ⟨236, true, (27567/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [92, 20, 60, 113, 25, 55], ⟨469, true, (33607/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [93, 21, 61, 114, 47, 106, 104], ⟨569, true, (6957/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [94, 106, 56, 28, 117, 112, 49], ⟨378, true, (132441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [30, 46, 8, 116, 125, 35, 59], ⟨16, true, (188411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [31, 47, 9, 117, 67, 58], ⟨126, true, (182969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [32, 48, 10, 118, 97, 53], ⟨146, false, (50879/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [33, 49, 11, 119, 84, 25, 107], ⟨168, false, (311339/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [93, 20, 119, 57, 74, 69, 123], ⟨67, true, (136347/1000000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (136347/1000000)⟩, ⟨168, false, (311339/1000000)⟩, ⟨146, false, (50879/100000)⟩, ⟨126, true, (182969/1000000)⟩, ⟨16, true, (188411/1000000)⟩, ⟨378, true, (132441/1000000)⟩, ⟨569, true, (6957/50000)⟩, ⟨469, true, (33607/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨67, true, (136347/1000000)⟩, ⟨168, false, (311339/1000000)⟩, ⟨146, false, (50879/100000)⟩, ⟨126, true, (182969/1000000)⟩, ⟨16, true, (188411/1000000)⟩, ⟨378, true, (132441/1000000)⟩, ⟨569, true, (6957/50000)⟩, ⟨469, true, (33607/125000)⟩, ⟨368, true, (20243/200000)⟩, ⟨346, false, (216541/500000)⟩, ⟨678, true, (38811/250000)⟩, ⟨567, true, (205791/1000000)⟩, ⟨347, true, (372129/1000000)⟩, ⟨267, true, (114573/1000000)⟩, ⟨257, true, (140207/500000)⟩, ⟨236, true, (27567/200000)⟩, ⟨579, true, (103667/1000000)⟩, ⟨456, true, (2193/12500)⟩, ⟨145, false, (218577/500000)⟩, ⟨13, true, (2109/5000)⟩, ⟨489, true, (7977/40000)⟩, ⟨689, true, (265747/1000000)⟩, ⟨468, true, (269241/1000000)⟩, ⟨169, true, (317881/1000000)⟩, ⟨156, true, (203339/500000)⟩, ⟨149, false, (225339/500000)⟩, ⟨148, true, (107947/200000)⟩, ⟨146, true, (426009/1000000)⟩, ⟨134, true, (281423/500000)⟩, ⟨128, true, (58781/125000)⟩, ⟨18, true, (17303/40000)⟩, ⟨14, true, (126047/250000)⟩, ⟨69, true, (101043/500000)⟩, ⟨234, true, (123719/500000)⟩, ⟨679, true, (130519/1000000)⟩, ⟨279, true, (33711/200000)⟩, ⟨346, true, (57311/250000)⟩, ⟨57, true, (89509/500000)⟩, ⟨56, true, (149337/1000000)⟩, ⟨478, true, (70747/200000)⟩, ⟨467, true, (240009/1000000)⟩, ⟨47, true, (5607/20000)⟩, ⟨138, true, (81341/500000)⟩, ⟨168, true, (30799/200000)⟩, ⟨268, true, (67577/500000)⟩, ⟨149, true, (204531/1000000)⟩, ⟨359, true, (169623/1000000)⟩, ⟨358, true, (107209/1000000)⟩, ⟨124, true, (713341/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 38, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 58, 63, 65, 67, 71, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 73, 40, 75, 94, 93, 92], ⟨27, true, (63499/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [3, 74, 41, 76, 71, 90], ⟨47, false, (401609/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [4, 75, 42, 77, 92, 71, 40], ⟨57, false, (7037/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [5, 76, 43, 78, 80, 27], ⟨157, true, (112931/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [6, 77, 44, 79, 49, 27], ⟨179, true, (95489/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [59, 77, 44, 80, 36, 35], ⟨17, true, (66017/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [60, 78, 45, 81, 54, 35], ⟨127, true, (166823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [61, 79, 46, 82, 89, 63, 54], ⟨357, false, (23283/40000)⟩⟩]
def state62 : List Endpoint := [⟨357, false, (23283/40000)⟩, ⟨127, true, (166823/1000000)⟩, ⟨17, true, (66017/500000)⟩, ⟨179, true, (95489/1000000)⟩, ⟨157, true, (112931/1000000)⟩, ⟨57, false, (7037/25000)⟩, ⟨47, false, (401609/1000000)⟩, ⟨27, true, (63499/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [62, 80, 47, 83, 36, 50], ⟨137, true, (102261/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [63, 81, 48, 84, 45, 87, 17], ⟨367, true, (113361/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [64, 82, 49, 85, 30, 63], ⟨789, false, (89133/200000)⟩⟩, ⟨.polynomial 67, [24, 84], ⟨124, true, (714423/1000000)⟩⟩, ⟨.polynomial 69, [53, 6, 87], ⟨14, true, (63173/125000)⟩⟩, ⟨.polynomial 72, [17, 101, 56], ⟨18, true, (217703/500000)⟩⟩, ⟨.polynomial 73, [14, 102, 24], ⟨78, true, (384591/1000000)⟩⟩, ⟨.polynomial 74, [103, 47, 36], ⟨89, true, (560833/1000000)⟩⟩]
def state63 : List Endpoint := [⟨89, true, (560833/1000000)⟩, ⟨78, true, (384591/1000000)⟩, ⟨18, true, (217703/500000)⟩, ⟨14, true, (63173/125000)⟩, ⟨124, true, (714423/1000000)⟩, ⟨789, false, (89133/200000)⟩, ⟨367, true, (113361/1000000)⟩, ⟨137, true, (102261/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 76, [31, 29, 6], ⟨237, true, (365769/1000000)⟩⟩, ⟨.polynomial 124, [81, 10, 92], ⟨247, false, (529023/1000000)⟩⟩, ⟨.polynomial 128, [102, 31, 58], ⟨247, true, (223791/500000)⟩⟩, ⟨.polynomial 128, [1, 103, 32], ⟨467, false, (6429/20000)⟩⟩, ⟨.polynomial 135, [104, 103, 27], ⟨249, true, (56857/125000)⟩⟩, ⟨.polynomial 109, [35, 14, 17], ⟨125, true, (70021/125000)⟩⟩, ⟨.polynomial 77, [25, 66, 65], ⟨128, true, (236059/500000)⟩⟩, ⟨.polynomial 78, [16, 58, 18], ⟨129, true, (430867/1000000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (430867/1000000)⟩, ⟨128, true, (236059/500000)⟩, ⟨125, true, (70021/125000)⟩, ⟨249, true, (56857/125000)⟩, ⟨467, false, (6429/20000)⟩, ⟨247, true, (223791/500000)⟩, ⟨247, false, (529023/1000000)⟩, ⟨237, true, (365769/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 110, [37, 68, 34], ⟨278, true, (404971/1000000)⟩⟩, ⟨.polynomial 1, [37, 16, 100], ⟨134, true, (56739/100000)⟩⟩, ⟨.polynomial 80, [22, 37, 99], ⟨156, true, (205861/500000)⟩⟩, ⟨.polynomial 81, [100, 22, 61], ⟨169, true, (9969/31250)⟩⟩, ⟨.polynomial 111, [122, 6, 121, 113, 92], ⟨25, true, (112987/500000)⟩⟩, ⟨.polynomial 82, [123, 5, 122, 8, 93], ⟨29, true, (103007/500000)⟩⟩, ⟨.polynomial 84, [18, 43, 114, 23, 12], ⟨126, true, (46013/250000)⟩⟩, ⟨.polynomial 112, [113, 73, 112, 110, 88], ⟨358, true, (107773/1000000)⟩⟩]
def state65 : List Endpoint := [⟨358, true, (107773/1000000)⟩, ⟨126, true, (46013/250000)⟩, ⟨29, true, (103007/500000)⟩, ⟨25, true, (112987/500000)⟩, ⟨169, true, (9969/31250)⟩, ⟨156, true, (205861/500000)⟩, ⟨134, true, (56739/100000)⟩, ⟨278, true, (404971/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 113, [126, 77, 19, 11, 96], ⟨49, true, (363747/1000000)⟩⟩, ⟨.polynomial 86, [66, 59, 21, 114, 90], ⟨248, true, (10141/40000)⟩⟩, ⟨.polynomial 136, [118, 79, 13, 61, 98], ⟨469, true, (269753/1000000)⟩⟩, ⟨.polynomial 114, [126, 51, 72, 81, 27], ⟨59, true, (85563/500000)⟩⟩, ⟨.polynomial 10, [118, 110, 115, 112, 54], ⟨359, true, (172041/1000000)⟩⟩, ⟨.polynomial 88, [24, 109, 23, 112, 91], ⟨17, true, (132601/1000000)⟩⟩, ⟨.polynomial 89, [26, 112, 14, 115, 100], ⟨149, true, (206117/1000000)⟩⟩, ⟨.polynomial 115, [13, 111, 81, 114, 93], ⟨137, true, (102901/1000000)⟩⟩]
def state66 : List Endpoint := [⟨137, true, (102901/1000000)⟩, ⟨149, true, (206117/1000000)⟩, ⟨17, true, (132601/1000000)⟩, ⟨359, true, (172041/1000000)⟩, ⟨59, true, (85563/500000)⟩, ⟨469, true, (269753/1000000)⟩, ⟨248, true, (10141/40000)⟩, ⟨49, true, (363747/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨137, true, (102901/1000000)⟩, ⟨149, true, (206117/1000000)⟩, ⟨17, true, (132601/1000000)⟩, ⟨359, true, (172041/1000000)⟩, ⟨59, true, (85563/500000)⟩, ⟨469, true, (269753/1000000)⟩, ⟨248, true, (10141/40000)⟩, ⟨49, true, (363747/1000000)⟩, ⟨358, true, (107773/1000000)⟩, ⟨126, true, (46013/250000)⟩, ⟨29, true, (103007/500000)⟩, ⟨25, true, (112987/500000)⟩, ⟨169, true, (9969/31250)⟩, ⟨156, true, (205861/500000)⟩, ⟨278, true, (404971/1000000)⟩, ⟨129, true, (430867/1000000)⟩, ⟨128, true, (236059/500000)⟩, ⟨249, true, (56857/125000)⟩, ⟨467, false, (6429/20000)⟩, ⟨247, true, (223791/500000)⟩, ⟨247, false, (529023/1000000)⟩, ⟨237, true, (365769/1000000)⟩, ⟨89, true, (560833/1000000)⟩, ⟨78, true, (384591/1000000)⟩, ⟨14, true, (63173/125000)⟩, ⟨124, true, (714423/1000000)⟩, ⟨789, false, (89133/200000)⟩, ⟨367, true, (113361/1000000)⟩, ⟨57, false, (7037/25000)⟩, ⟨47, false, (401609/1000000)⟩, ⟨27, true, (63499/500000)⟩, ⟨67, true, (136347/1000000)⟩, ⟨168, false, (311339/1000000)⟩, ⟨146, false, (50879/100000)⟩, ⟨16, true, (188411/1000000)⟩, ⟨378, true, (132441/1000000)⟩, ⟨569, true, (6957/50000)⟩, ⟨368, true, (20243/200000)⟩, ⟨346, false, (216541/500000)⟩, ⟨678, true, (38811/250000)⟩, ⟨567, true, (205791/1000000)⟩, ⟨347, true, (372129/1000000)⟩, ⟨267, true, (114573/1000000)⟩, ⟨257, true, (140207/500000)⟩, ⟨236, true, (27567/200000)⟩, ⟨579, true, (103667/1000000)⟩, ⟨456, true, (2193/12500)⟩, ⟨13, true, (2109/5000)⟩, ⟨468, true, (269241/1000000)⟩, ⟨149, false, (225339/500000)⟩, ⟨148, true, (107947/200000)⟩, ⟨146, true, (426009/1000000)⟩, ⟨69, true, (101043/500000)⟩, ⟨478, true, (70747/200000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 62, 65, 66, 67, 72, 79, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 116, [82, 78, 80, 13, 33], ⟨157, true, (113853/1000000)⟩⟩, ⟨.polynomial 130, [81, 13, 2, 79, 34], ⟨179, true, (19197/200000)⟩⟩, ⟨.polynomial 131, [91, 41, 44, 50, 20], ⟨268, true, (70439/500000)⟩⟩, ⟨.polynomial 125, [86, 51, 40, 54, 41], ⟨168, true, (78689/500000)⟩⟩, ⟨.polynomial 137, [33, 30, 96, 57, 27], ⟨479, false, (379847/1000000)⟩⟩, ⟨.polynomial 117, [24, 82, 19, 85, 62], ⟨127, true, (20917/125000)⟩⟩, ⟨.polynomial 117, [72, 63, 25, 83, 20], ⟨147, false, (15753/100000)⟩⟩, ⟨.polynomial 126, [98, 57, 23, 93, 75], ⟨138, true, (166017/1000000)⟩⟩]
def state67 : List Endpoint := [⟨138, true, (166017/1000000)⟩, ⟨147, false, (15753/100000)⟩, ⟨127, true, (20917/125000)⟩, ⟨479, false, (379847/1000000)⟩, ⟨168, true, (78689/500000)⟩, ⟨268, true, (70439/500000)⟩, ⟨179, true, (19197/200000)⟩, ⟨157, true, (113853/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 91, [25, 87, 23, 89, 57], ⟨259, true, (91387/500000)⟩⟩, ⟨.polynomial 118, [30, 102, 44, 106, 100, 40, 73], ⟨36, true, (98347/1000000)⟩⟩, ⟨.polynomial 92, [35, 102, 11, 40, 27, 12, 75], ⟨47, true, (283217/1000000)⟩⟩, ⟨.polynomial 138, [93, 103, 90, 0, 92, 13, 39], ⟨149, true, (207149/1000000)⟩⟩, ⟨.polynomial 27, [63, 104, 90, 19, 92, 64, 84], ⟨467, true, (759/3125)⟩⟩, ⟨.polynomial 28, [93, 35, 90, 20, 63, 105, 85], ⟨478, true, (179289/500000)⟩⟩, ⟨.polynomial 139, [109, 56, 60, 44, 108, 57, 34], ⟨56, true, (15173/100000)⟩⟩, ⟨.polynomial 95, [60, 62, 107, 99, 19, 15, 75], ⟨57, true, (181157/1000000)⟩⟩]
def state68 : List Endpoint := [⟨57, true, (181157/1000000)⟩, ⟨56, true, (15173/100000)⟩, ⟨478, true, (179289/500000)⟩, ⟨467, true, (759/3125)⟩, ⟨149, true, (207149/1000000)⟩, ⟨47, true, (283217/1000000)⟩, ⟨36, true, (98347/1000000)⟩, ⟨259, true, (91387/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 96, [41, 53, 66, 60, 22, 99, 72], ⟨346, true, (233409/1000000)⟩⟩, ⟨.polynomial 99, [47, 5, 109, 42, 27, 97, 92], ⟨279, true, (169603/1000000)⟩⟩, ⟨.polynomial 132, [60, 6, 0, 69, 106, 98, 87], ⟨679, true, (132643/1000000)⟩⟩, ⟨.polynomial 119, [105, 28, 25, 102, 110, 70, 51], ⟨234, true, (257961/1000000)⟩⟩, ⟨.polynomial 140, [8, 17, 35, 68, 37, 16, 89], ⟨689, true, (274799/1000000)⟩⟩, ⟨.polynomial 120, [120, 33, 45, 109, 119, 26, 90], ⟨69, true, (20421/100000)⟩⟩, ⟨.polynomial 39, [118, 20, 106, 114, 69, 67, 96], ⟨379, true, (11991/40000)⟩⟩, ⟨.polynomial 41, [13, 117, 6], ⟨34, true, (106189/250000)⟩⟩]
def state69 : List Endpoint := [⟨34, true, (106189/250000)⟩, ⟨379, true, (11991/40000)⟩, ⟨69, true, (20421/100000)⟩, ⟨689, true, (274799/1000000)⟩, ⟨234, true, (257961/1000000)⟩, ⟨679, true, (132643/1000000)⟩, ⟨279, true, (169603/1000000)⟩, ⟨346, true, (233409/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 43, [13, 26, 104], ⟨14, true, (254409/500000)⟩⟩, ⟨.polynomial 102, [9, 27, 24], ⟨15, true, (427611/1000000)⟩⟩, ⟨.polynomial 45, [60, 119, 22], ⟨18, true, (438789/1000000)⟩⟩, ⟨.polynomial 103, [29, 99, 119], ⟨179, false, (7709/50000)⟩⟩, ⟨.polynomial 141, [121, 6, 7], ⟨89, true, (572009/1000000)⟩⟩, ⟨.polynomial 46, [73, 38, 112], ⟨123, true, (414887/1000000)⟩⟩, ⟨.polynomial 47, [99, 24, 110], ⟨247, false, (52851/100000)⟩⟩, ⟨.polynomial 134, [120, 73, 18], ⟨247, true, (450453/1000000)⟩⟩]
def state70 : List Endpoint := [⟨247, true, (450453/1000000)⟩, ⟨247, false, (52851/100000)⟩, ⟨123, true, (414887/1000000)⟩, ⟨89, true, (572009/1000000)⟩, ⟨179, false, (7709/50000)⟩, ⟨18, true, (438789/1000000)⟩, ⟨15, true, (427611/1000000)⟩, ⟨14, true, (254409/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 48, [121, 120, 37], ⟨249, true, (455753/1000000)⟩⟩, ⟨.polynomial 104, [76, 27, 32], ⟨125, true, (561603/1000000)⟩⟩, ⟨.polynomial 49, [43, 31, 30], ⟨128, true, (120577/250000)⟩⟩, ⟨.polynomial 51, [77, 32, 74], ⟨278, true, (82139/200000)⟩⟩, ⟨.polynomial 52, [77, 36, 116], ⟨134, true, (56803/100000)⟩⟩, ⟨.polynomial 54, [117, 24, 115], ⟨146, true, (5361/12500)⟩⟩, ⟨.polynomial 55, [118, 24, 115], ⟨148, true, (272289/500000)⟩⟩, ⟨.polynomial 105, [119, 34, 11], ⟨149, false, (441027/1000000)⟩⟩]
def state71 : List Endpoint := [⟨149, false, (441027/1000000)⟩, ⟨148, true, (272289/500000)⟩, ⟨146, true, (5361/12500)⟩, ⟨134, true, (56803/100000)⟩, ⟨278, true, (82139/200000)⟩, ⟨128, true, (120577/250000)⟩, ⟨125, true, (561603/1000000)⟩, ⟨249, true, (455753/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨149, false, (441027/1000000)⟩, ⟨148, true, (272289/500000)⟩, ⟨146, true, (5361/12500)⟩, ⟨134, true, (56803/100000)⟩, ⟨278, true, (82139/200000)⟩, ⟨128, true, (120577/250000)⟩, ⟨125, true, (561603/1000000)⟩, ⟨249, true, (455753/1000000)⟩, ⟨247, true, (450453/1000000)⟩, ⟨247, false, (52851/100000)⟩, ⟨123, true, (414887/1000000)⟩, ⟨89, true, (572009/1000000)⟩, ⟨18, true, (438789/1000000)⟩, ⟨15, true, (427611/1000000)⟩, ⟨14, true, (254409/500000)⟩, ⟨34, true, (106189/250000)⟩, ⟨379, true, (11991/40000)⟩, ⟨69, true, (20421/100000)⟩, ⟨689, true, (274799/1000000)⟩, ⟨234, true, (257961/1000000)⟩, ⟨679, true, (132643/1000000)⟩, ⟨279, true, (169603/1000000)⟩, ⟨346, true, (233409/1000000)⟩, ⟨57, true, (181157/1000000)⟩, ⟨56, true, (15173/100000)⟩, ⟨478, true, (179289/500000)⟩, ⟨467, true, (759/3125)⟩, ⟨149, true, (207149/1000000)⟩, ⟨47, true, (283217/1000000)⟩, ⟨36, true, (98347/1000000)⟩, ⟨259, true, (91387/500000)⟩, ⟨138, true, (166017/1000000)⟩, ⟨147, false, (15753/100000)⟩, ⟨127, true, (20917/125000)⟩, ⟨168, true, (78689/500000)⟩, ⟨268, true, (70439/500000)⟩, ⟨179, true, (19197/200000)⟩, ⟨157, true, (113853/1000000)⟩, ⟨17, true, (132601/1000000)⟩, ⟨359, true, (172041/1000000)⟩, ⟨59, true, (85563/500000)⟩, ⟨358, true, (107773/1000000)⟩, ⟨126, true, (46013/250000)⟩, ⟨25, true, (112987/500000)⟩, ⟨78, true, (384591/1000000)⟩, ⟨124, true, (714423/1000000)⟩, ⟨789, false, (89133/200000)⟩, ⟨367, true, (113361/1000000)⟩, ⟨47, false, (401609/1000000)⟩, ⟨27, true, (63499/500000)⟩, ⟨67, true, (136347/1000000)⟩, ⟨146, false, (50879/100000)⟩, ⟨16, true, (188411/1000000)⟩, ⟨378, true, (132441/1000000)⟩, ⟨569, true, (6957/50000)⟩, ⟨567, true, (205791/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 42, 43, 44, 48, 49, 51, 63, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 80, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 122, [37, 55, 80], ⟨156, true, (103161/250000)⟩⟩, ⟨.polynomial 57, [81, 37, 21], ⟨169, true, (80407/250000)⟩⟩, ⟨.polynomial 142, [99, 50], ⟨457, true, (84587/500000)⟩⟩, ⟨.polynomial 63, [4, 54], ⟨468, true, (273731/1000000)⟩⟩, ⟨.polynomial 123, [29, 50], ⟨489, true, (40473/200000)⟩⟩, ⟨.polynomial 107, [18], ⟨13, true, (427611/1000000)⟩⟩, ⟨.polynomial 65, [9], ⟨145, false, (43197/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [85, 54, 57, 36, 104, 96, 4], ⟨456, true, (5489/31250)⟩⟩]
def state72 : List Endpoint := [⟨456, true, (5489/31250)⟩, ⟨145, false, (43197/100000)⟩, ⟨13, true, (427611/1000000)⟩, ⟨489, true, (40473/200000)⟩, ⟨468, true, (273731/1000000)⟩, ⟨457, true, (84587/500000)⟩, ⟨169, true, (80407/250000)⟩, ⟨156, true, (103161/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [85, 90, 46, 36, 48, 91, 89], ⟨579, true, (104011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [84, 43, 104, 61, 111, 19, 102], ⟨236, true, (138369/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [84, 46, 104, 48, 53, 16, 40], ⟨257, true, (286459/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [85, 47, 105, 49, 110, 53, 101], ⟨267, true, (3603/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [86, 48, 106, 50, 27, 15, 99], ⟨347, true, (187703/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [87, 49, 107, 51, 37, 12, 67], ⟨567, true, (209297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [86, 99, 56, 4, 18, 67, 93], ⟨678, true, (78977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [72, 62, 3, 5, 88, 71], ⟨346, false, (54031/125000)⟩⟩]
def state73 : List Endpoint := [⟨346, false, (54031/125000)⟩, ⟨678, true, (78977/500000)⟩, ⟨567, true, (209297/1000000)⟩, ⟨347, true, (187703/500000)⟩, ⟨267, true, (3603/31250)⟩, ⟨257, true, (286459/1000000)⟩, ⟨236, true, (138369/1000000)⟩, ⟨579, true, (104011/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 18, 58, 107, 109, 104, 47], ⟨368, true, (12701/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [88, 19, 59, 108, 24, 44], ⟨469, true, (54441/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [89, 20, 60, 109, 48, 101, 99], ⟨569, true, (8863/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [90, 101, 52, 27, 112, 107, 50], ⟨378, true, (67347/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [29, 46, 8, 111, 120, 34, 58], ⟨16, true, (4767/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [30, 47, 9, 112, 66, 54], ⟨126, true, (92649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [31, 48, 10, 113, 93, 54], ⟨146, false, (505667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [32, 49, 11, 114, 81, 24, 102], ⟨168, false, (76713/250000)⟩⟩]
def state74 : List Endpoint := [⟨168, false, (76713/250000)⟩, ⟨146, false, (505667/1000000)⟩, ⟨126, true, (92649/500000)⟩, ⟨16, true, (4767/25000)⟩, ⟨378, true, (67347/500000)⟩, ⟨569, true, (8863/62500)⟩, ⟨469, true, (54441/200000)⟩, ⟨368, true, (12701/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [89, 42, 114, 59, 73, 68, 118], ⟨67, true, (137291/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 105, 51, 107, 126, 125, 124], ⟨27, true, (15901/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [3, 106, 52, 108, 103, 122], ⟨47, false, (80003/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [4, 107, 53, 109, 124, 103, 51], ⟨57, false, (279277/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [5, 108, 54, 110, 112, 27], ⟨157, true, (57363/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [6, 109, 55, 111, 56, 27], ⟨179, true, (389/4000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [91, 109, 55, 112, 44, 42], ⟨17, true, (66781/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [92, 110, 56, 113, 76, 36], ⟨127, true, (42169/250000)⟩⟩]
def state75 : List Endpoint := [⟨127, true, (42169/250000)⟩, ⟨17, true, (66781/500000)⟩, ⟨179, true, (389/4000)⟩, ⟨157, true, (57363/500000)⟩, ⟨57, false, (279277/1000000)⟩, ⟨47, false, (80003/200000)⟩, ⟨27, true, (15901/125000)⟩, ⟨67, true, (137291/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨127, true, (42169/250000)⟩, ⟨17, true, (66781/500000)⟩, ⟨179, true, (389/4000)⟩, ⟨157, true, (57363/500000)⟩, ⟨57, false, (279277/1000000)⟩, ⟨47, false, (80003/200000)⟩, ⟨27, true, (15901/125000)⟩, ⟨67, true, (137291/1000000)⟩, ⟨168, false, (76713/250000)⟩, ⟨146, false, (505667/1000000)⟩, ⟨126, true, (92649/500000)⟩, ⟨16, true, (4767/25000)⟩, ⟨378, true, (67347/500000)⟩, ⟨569, true, (8863/62500)⟩, ⟨469, true, (54441/200000)⟩, ⟨368, true, (12701/125000)⟩, ⟨346, false, (54031/125000)⟩, ⟨678, true, (78977/500000)⟩, ⟨567, true, (209297/1000000)⟩, ⟨347, true, (187703/500000)⟩, ⟨267, true, (3603/31250)⟩, ⟨257, true, (286459/1000000)⟩, ⟨236, true, (138369/1000000)⟩, ⟨579, true, (104011/1000000)⟩, ⟨456, true, (5489/31250)⟩, ⟨145, false, (43197/100000)⟩, ⟨13, true, (427611/1000000)⟩, ⟨489, true, (40473/200000)⟩, ⟨468, true, (273731/1000000)⟩, ⟨149, false, (441027/1000000)⟩, ⟨148, true, (272289/500000)⟩, ⟨146, true, (5361/12500)⟩, ⟨134, true, (56803/100000)⟩, ⟨89, true, (572009/1000000)⟩, ⟨379, true, (11991/40000)⟩, ⟨69, true, (20421/100000)⟩, ⟨234, true, (257961/1000000)⟩, ⟨679, true, (132643/1000000)⟩, ⟨279, true, (169603/1000000)⟩, ⟨346, true, (233409/1000000)⟩, ⟨57, true, (181157/1000000)⟩, ⟨478, true, (179289/500000)⟩, ⟨467, true, (759/3125)⟩, ⟨149, true, (207149/1000000)⟩, ⟨47, true, (283217/1000000)⟩, ⟨138, true, (166017/1000000)⟩, ⟨168, true, (78689/500000)⟩, ⟨268, true, (70439/500000)⟩, ⟨359, true, (172041/1000000)⟩, ⟨358, true, (107773/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨125, false, (381871851557/500000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 43, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 63, 66, 67, 71, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [55, 73, 41, 76, 83, 57, 49], ⟨357, false, (116399/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [56, 74, 42, 77, 33, 46], ⟨137, true, (103461/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [57, 75, 43, 78, 41, 81, 17], ⟨367, true, (114003/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [58, 76, 44, 79, 30, 57], ⟨789, false, (1781/4000)⟩⟩, ⟨.polynomial 67, [24, 78], ⟨124, true, (357573/500000)⟩⟩, ⟨.polynomial 69, [49, 6, 81], ⟨14, true, (509779/1000000)⟩⟩, ⟨.polynomial 72, [17, 95, 52], ⟨18, true, (220529/500000)⟩⟩, ⟨.polynomial 73, [14, 96, 24], ⟨78, true, (77649/200000)⟩⟩]
def state76 : List Endpoint := [⟨78, true, (77649/200000)⟩, ⟨18, true, (220529/500000)⟩, ⟨14, true, (509779/1000000)⟩, ⟨124, true, (357573/500000)⟩, ⟨789, false, (1781/4000)⟩, ⟨367, true, (114003/1000000)⟩, ⟨137, true, (103461/1000000)⟩, ⟨357, false, (116399/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 76, [30, 28, 5], ⟨237, true, (91917/250000)⟩⟩, ⟨.polynomial 124, [74, 9, 85], ⟨247, false, (52717/100000)⟩⟩, ⟨.polynomial 128, [95, 30, 52], ⟨247, true, (56397/125000)⟩⟩, ⟨.polynomial 128, [1, 96, 31], ⟨467, false, (159437/500000)⟩⟩, ⟨.polynomial 135, [97, 96, 26], ⟨249, true, (91641/200000)⟩⟩, ⟨.polynomial 109, [34, 13, 16], ⟨125, true, (569861/1000000)⟩⟩, ⟨.polynomial 77, [24, 61, 60], ⟨128, true, (241777/500000)⟩⟩, ⟨.polynomial 78, [15, 53, 17], ⟨129, true, (435529/1000000)⟩⟩]
def state77 : List Endpoint := [⟨129, true, (435529/1000000)⟩, ⟨128, true, (241777/500000)⟩, ⟨125, true, (569861/1000000)⟩, ⟨249, true, (91641/200000)⟩, ⟨467, false, (159437/500000)⟩, ⟨247, true, (56397/125000)⟩, ⟨247, false, (52717/100000)⟩, ⟨237, true, (91917/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 110, [36, 63, 33], ⟨278, true, (25883/62500)⟩⟩, ⟨.polynomial 1, [36, 15, 93], ⟨134, true, (571867/1000000)⟩⟩, ⟨.polynomial 143, [16, 52, 20], ⟨139, true, (250243/500000)⟩⟩, ⟨.polynomial 80, [22, 37, 93], ⟨156, true, (417023/1000000)⟩⟩, ⟨.polynomial 81, [94, 22, 57], ⟨169, true, (322893/1000000)⟩⟩, ⟨.polynomial 111, [116, 7, 115, 107, 86], ⟨25, true, (114701/500000)⟩⟩, ⟨.polynomial 82, [117, 6, 116, 9, 87], ⟨29, true, (208057/1000000)⟩⟩, ⟨.polynomial 84, [18, 43, 108, 23, 13], ⟨126, true, (46541/250000)⟩⟩]
def state78 : List Endpoint := [⟨126, true, (46541/250000)⟩, ⟨29, true, (208057/1000000)⟩, ⟨25, true, (114701/500000)⟩, ⟨169, true, (322893/1000000)⟩, ⟨156, true, (417023/1000000)⟩, ⟨139, true, (250243/500000)⟩, ⟨134, true, (571867/1000000)⟩, ⟨278, true, (25883/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 112, [107, 69, 106, 104, 82], ⟨358, true, (6773/62500)⟩⟩, ⟨.polynomial 113, [120, 68, 19, 12, 90], ⟨49, true, (92343/250000)⟩⟩, ⟨.polynomial 86, [62, 56, 21, 108, 84], ⟨248, true, (131197/500000)⟩⟩, ⟨.polynomial 136, [112, 70, 14, 58, 92], ⟨469, true, (136769/500000)⟩⟩, ⟨.polynomial 114, [120, 51, 68, 76, 27], ⟨59, true, (4323/25000)⟩⟩, ⟨.polynomial 10, [112, 104, 109, 106, 54], ⟨359, true, (34821/200000)⟩⟩, ⟨.polynomial 88, [24, 103, 23, 106, 85], ⟨17, true, (134017/1000000)⟩⟩, ⟨.polynomial 89, [26, 106, 15, 109, 94], ⟨149, true, (103747/500000)⟩⟩]
def state79 : List Endpoint := [⟨149, true, (103747/500000)⟩, ⟨17, true, (134017/1000000)⟩, ⟨359, true, (34821/200000)⟩, ⟨59, true, (4323/25000)⟩, ⟨469, true, (136769/500000)⟩, ⟨248, true, (131197/500000)⟩, ⟨49, true, (92343/250000)⟩, ⟨358, true, (6773/62500)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 115, [14, 105, 77, 108, 87], ⟨137, true, (52001/500000)⟩⟩, ⟨.polynomial 116, [111, 107, 109, 13, 42], ⟨157, true, (115531/1000000)⟩⟩, ⟨.polynomial 130, [110, 13, 2, 108, 43], ⟨179, true, (48773/500000)⟩⟩, ⟨.polynomial 131, [120, 52, 55, 63, 23], ⟨268, true, (145041/1000000)⟩⟩, ⟨.polynomial 125, [115, 64, 51, 67, 52], ⟨168, true, (15971/100000)⟩⟩, ⟨.polynomial 137, [42, 33, 125, 78, 29], ⟨479, false, (74571/200000)⟩⟩, ⟨.polynomial 117, [27, 111, 21, 114, 91], ⟨127, true, (84919/500000)⟩⟩, ⟨.polynomial 117, [101, 92, 28, 112, 22], ⟨147, false, (3831/25000)⟩⟩]
def state80 : List Endpoint := [⟨147, false, (3831/25000)⟩, ⟨127, true, (84919/500000)⟩, ⟨479, false, (74571/200000)⟩, ⟨168, true, (15971/100000)⟩, ⟨268, true, (145041/1000000)⟩, ⟨179, true, (48773/500000)⟩, ⟨157, true, (115531/1000000)⟩, ⟨137, true, (52001/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨147, false, (3831/25000)⟩, ⟨127, true, (84919/500000)⟩, ⟨479, false, (74571/200000)⟩, ⟨168, true, (15971/100000)⟩, ⟨268, true, (145041/1000000)⟩, ⟨179, true, (48773/500000)⟩, ⟨157, true, (115531/1000000)⟩, ⟨137, true, (52001/500000)⟩, ⟨149, true, (103747/500000)⟩, ⟨17, true, (134017/1000000)⟩, ⟨359, true, (34821/200000)⟩, ⟨59, true, (4323/25000)⟩, ⟨469, true, (136769/500000)⟩, ⟨248, true, (131197/500000)⟩, ⟨49, true, (92343/250000)⟩, ⟨358, true, (6773/62500)⟩, ⟨126, true, (46541/250000)⟩, ⟨29, true, (208057/1000000)⟩, ⟨25, true, (114701/500000)⟩, ⟨169, true, (322893/1000000)⟩, ⟨139, true, (250243/500000)⟩, ⟨129, true, (435529/1000000)⟩, ⟨128, true, (241777/500000)⟩, ⟨249, true, (91641/200000)⟩, ⟨247, false, (52717/100000)⟩, ⟨237, true, (91917/250000)⟩, ⟨78, true, (77649/200000)⟩, ⟨14, true, (509779/1000000)⟩, ⟨124, true, (357573/500000)⟩, ⟨789, false, (1781/4000)⟩, ⟨367, true, (114003/1000000)⟩, ⟨57, false, (279277/1000000)⟩, ⟨47, false, (80003/200000)⟩, ⟨27, true, (15901/125000)⟩, ⟨67, true, (137291/1000000)⟩, ⟨168, false, (76713/250000)⟩, ⟨146, false, (505667/1000000)⟩, ⟨16, true, (4767/25000)⟩, ⟨378, true, (67347/500000)⟩, ⟨569, true, (8863/62500)⟩, ⟨368, true, (12701/125000)⟩, ⟨678, true, (78977/500000)⟩, ⟨567, true, (209297/1000000)⟩, ⟨347, true, (187703/500000)⟩, ⟨267, true, (3603/31250)⟩, ⟨257, true, (286459/1000000)⟩, ⟨236, true, (138369/1000000)⟩, ⟨579, true, (104011/1000000)⟩, ⟨456, true, (5489/31250)⟩, ⟨13, true, (427611/1000000)⟩, ⟨468, true, (273731/1000000)⟩, ⟨149, false, (441027/1000000)⟩, ⟨148, true, (272289/500000)⟩, ⟨146, true, (5361/12500)⟩, ⟨89, true, (572009/1000000)⟩, ⟨69, true, (20421/100000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨278, false, (600055088877/1000000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 27, 30, 31, 32, 34, 35, 36, 37, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 73, 75, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 126, [92, 52, 22, 87, 69], ⟨138, true, (10543/62500)⟩⟩, ⟨.polynomial 91, [24, 81, 22, 83, 52], ⟨259, true, (94231/500000)⟩⟩, ⟨.polynomial 118, [27, 96, 40, 100, 94, 36, 68], ⟨36, true, (99137/1000000)⟩⟩, ⟨.polynomial 92, [31, 96, 11, 36, 26, 12, 70], ⟨47, true, (28577/100000)⟩⟩, ⟨.polynomial 138, [87, 97, 84, 0, 86, 13, 35], ⟨149, true, (42021/200000)⟩⟩, ⟨.polynomial 27, [58, 98, 84, 19, 86, 60, 78], ⟨467, true, (6137/25000)⟩⟩, ⟨.polynomial 28, [87, 60, 84, 20, 58, 99, 79], ⟨478, true, (181939/500000)⟩⟩, ⟨.polynomial 139, [103, 51, 55, 40, 102, 52, 31], ⟨56, true, (19229/125000)⟩⟩]
def state81 : List Endpoint := [⟨56, true, (19229/125000)⟩, ⟨478, true, (181939/500000)⟩, ⟨467, true, (6137/25000)⟩, ⟨149, true, (42021/200000)⟩, ⟨47, true, (28577/100000)⟩, ⟨36, true, (99137/1000000)⟩, ⟨259, true, (94231/500000)⟩, ⟨138, true, (10543/62500)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 95, [55, 57, 101, 93, 19, 15, 70], ⟨57, true, (182807/1000000)⟩⟩, ⟨.polynomial 96, [37, 49, 61, 55, 22, 93, 67], ⟨346, true, (118169/500000)⟩⟩, ⟨.polynomial 99, [43, 5, 103, 38, 27, 91, 86], ⟨279, true, (170629/1000000)⟩⟩, ⟨.polynomial 132, [55, 6, 0, 64, 100, 92, 81], ⟨679, true, (3361/25000)⟩⟩, ⟨.polynomial 119, [99, 28, 25, 96, 104, 65, 47], ⟨234, true, (265931/1000000)⟩⟩, ⟨.polynomial 140, [8, 17, 34, 63, 36, 16, 83], ⟨689, true, (8829/31250)⟩⟩, ⟨.polynomial 120, [114, 33, 41, 103, 113, 26, 84], ⟨69, true, (206549/1000000)⟩⟩, ⟨.polynomial 39, [112, 20, 100, 108, 64, 62, 90], ⟨379, true, (37867/125000)⟩⟩]
def state82 : List Endpoint := [⟨379, true, (37867/125000)⟩, ⟨69, true, (206549/1000000)⟩, ⟨689, true, (8829/31250)⟩, ⟨234, true, (265931/1000000)⟩, ⟨679, true, (3361/25000)⟩, ⟨279, true, (170629/1000000)⟩, ⟨346, true, (118169/500000)⟩, ⟨57, true, (182807/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 41, [13, 111, 6], ⟨34, true, (17139/40000)⟩⟩, ⟨.polynomial 144, [66, 90, 37], ⟨39, true, (137079/250000)⟩⟩, ⟨.polynomial 43, [14, 27, 99], ⟨14, true, (512787/1000000)⟩⟩, ⟨.polynomial 102, [10, 28, 25], ⟨15, true, (86471/200000)⟩⟩, ⟨.polynomial 45, [57, 114, 23], ⟨18, true, (44339/100000)⟩⟩, ⟨.polynomial 103, [30, 94, 114], ⟨179, false, (38191/250000)⟩⟩, ⟨.polynomial 141, [116, 7, 8], ⟨89, true, (582077/1000000)⟩⟩, ⟨.polynomial 46, [69, 39, 107], ⟨123, true, (417533/1000000)⟩⟩]
def state83 : List Endpoint := [⟨123, true, (417533/1000000)⟩, ⟨89, true, (582077/1000000)⟩, ⟨179, false, (38191/250000)⟩, ⟨18, true, (44339/100000)⟩, ⟨15, true, (86471/200000)⟩, ⟨14, true, (512787/1000000)⟩, ⟨39, true, (137079/250000)⟩, ⟨34, true, (17139/40000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 47, [94, 25, 105], ⟨247, false, (65751/125000)⟩⟩, ⟨.polynomial 134, [115, 69, 19], ⟨247, true, (28361/62500)⟩⟩, ⟨.polynomial 48, [116, 115, 38], ⟨249, true, (229769/500000)⟩⟩, ⟨.polynomial 104, [72, 28, 33], ⟨125, true, (142957/250000)⟩⟩, ⟨.polynomial 49, [44, 32, 31], ⟨128, true, (98183/200000)⟩⟩, ⟨.polynomial 51, [73, 33, 70], ⟨278, true, (418291/1000000)⟩⟩, ⟨.polynomial 52, [73, 37, 111], ⟨134, true, (71551/125000)⟩⟩, ⟨.polynomial 54, [112, 25, 110], ⟨146, true, (10787/25000)⟩⟩]
def state84 : List Endpoint := [⟨146, true, (10787/25000)⟩, ⟨134, true, (71551/125000)⟩, ⟨278, true, (418291/1000000)⟩, ⟨128, true, (98183/200000)⟩, ⟨125, true, (142957/250000)⟩, ⟨249, true, (229769/500000)⟩, ⟨247, true, (28361/62500)⟩, ⟨247, false, (65751/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨146, true, (10787/25000)⟩, ⟨134, true, (71551/125000)⟩, ⟨278, true, (418291/1000000)⟩, ⟨128, true, (98183/200000)⟩, ⟨125, true, (142957/250000)⟩, ⟨249, true, (229769/500000)⟩, ⟨247, true, (28361/62500)⟩, ⟨247, false, (65751/125000)⟩, ⟨123, true, (417533/1000000)⟩, ⟨89, true, (582077/1000000)⟩, ⟨179, false, (38191/250000)⟩, ⟨18, true, (44339/100000)⟩, ⟨15, true, (86471/200000)⟩, ⟨14, true, (512787/1000000)⟩, ⟨39, true, (137079/250000)⟩, ⟨34, true, (17139/40000)⟩, ⟨379, true, (37867/125000)⟩, ⟨69, true, (206549/1000000)⟩, ⟨689, true, (8829/31250)⟩, ⟨234, true, (265931/1000000)⟩, ⟨679, true, (3361/25000)⟩, ⟨279, true, (170629/1000000)⟩, ⟨346, true, (118169/500000)⟩, ⟨57, true, (182807/1000000)⟩, ⟨56, true, (19229/125000)⟩, ⟨478, true, (181939/500000)⟩, ⟨467, true, (6137/25000)⟩, ⟨149, true, (42021/200000)⟩, ⟨47, true, (28577/100000)⟩, ⟨36, true, (99137/1000000)⟩, ⟨259, true, (94231/500000)⟩, ⟨138, true, (10543/62500)⟩, ⟨147, false, (3831/25000)⟩, ⟨127, true, (84919/500000)⟩, ⟨479, false, (74571/200000)⟩, ⟨168, true, (15971/100000)⟩, ⟨268, true, (145041/1000000)⟩, ⟨179, true, (48773/500000)⟩, ⟨157, true, (115531/1000000)⟩, ⟨17, true, (134017/1000000)⟩, ⟨359, true, (34821/200000)⟩, ⟨59, true, (4323/25000)⟩, ⟨358, true, (6773/62500)⟩, ⟨126, true, (46541/250000)⟩, ⟨25, true, (114701/500000)⟩, ⟨78, true, (77649/200000)⟩, ⟨124, true, (357573/500000)⟩, ⟨789, false, (1781/4000)⟩, ⟨367, true, (114003/1000000)⟩, ⟨47, false, (80003/200000)⟩, ⟨27, true, (15901/125000)⟩, ⟨67, true, (137291/1000000)⟩, ⟨146, false, (505667/1000000)⟩, ⟨16, true, (4767/25000)⟩, ⟨378, true, (67347/500000)⟩, ⟨569, true, (8863/62500)⟩, ⟨567, true, (209297/1000000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 47, 48, 50, 58, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 55, [81, 25, 78], ⟨148, true, (274939/500000)⟩⟩, ⟨.polynomial 105, [82, 35, 11], ⟨149, false, (432619/1000000)⟩⟩, ⟨.polynomial 122, [40, 58, 81], ⟨156, true, (104457/250000)⟩⟩, ⟨.polynomial 57, [82, 40, 23], ⟨169, true, (162493/500000)⟩⟩, ⟨.polynomial 142, [100, 53], ⟨457, true, (21201/125000)⟩⟩, ⟨.polynomial 63, [4, 57], ⟨468, true, (139037/500000)⟩⟩, ⟨.polynomial 123, [31, 53], ⟨489, true, (205503/1000000)⟩⟩, ⟨.polynomial 107, [19], ⟨13, true, (86471/200000)⟩⟩]
def state85 : List Endpoint := [⟨13, true, (86471/200000)⟩, ⟨489, true, (205503/1000000)⟩, ⟨468, true, (139037/500000)⟩, ⟨457, true, (21201/125000)⟩, ⟨169, true, (162493/500000)⟩, ⟨156, true, (104457/250000)⟩, ⟨149, false, (432619/1000000)⟩, ⟨148, true, (274939/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 65, [9], ⟨145, false, (53449/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [86, 57, 60, 38, 105, 97, 4], ⟨456, true, (175939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [86, 91, 49, 38, 51, 92, 90], ⟨579, true, (13033/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 46, 105, 64, 112, 19, 103], ⟨236, true, (69371/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [85, 49, 105, 51, 56, 16, 42], ⟨257, true, (58571/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [86, 50, 106, 52, 111, 56, 102], ⟨267, true, (115813/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [87, 51, 107, 53, 29, 15, 100], ⟨347, true, (94531/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [88, 52, 108, 54, 39, 12, 70], ⟨567, true, (212487/1000000)⟩⟩]
def state86 : List Endpoint := [⟨567, true, (212487/1000000)⟩, ⟨347, true, (94531/250000)⟩, ⟨267, true, (115813/1000000)⟩, ⟨257, true, (58571/200000)⟩, ⟨236, true, (69371/500000)⟩, ⟨579, true, (13033/125000)⟩, ⟨456, true, (175939/1000000)⟩, ⟨145, false, (53449/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [87, 100, 59, 4, 18, 70, 94], ⟨678, true, (20011/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [75, 65, 3, 5, 89, 74], ⟨346, false, (107913/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 18, 61, 108, 110, 105, 49], ⟨368, true, (101923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [89, 19, 62, 109, 24, 46], ⟨469, true, (138063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [90, 20, 63, 110, 50, 102, 100], ⟨569, true, (29043/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [91, 102, 54, 27, 113, 108, 52], ⟨378, true, (68269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [29, 48, 8, 112, 121, 35, 61], ⟨16, true, (192677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [30, 49, 9, 113, 69, 56], ⟨126, true, (46871/250000)⟩⟩]
def state87 : List Endpoint := [⟨126, true, (46871/250000)⟩, ⟨16, true, (192677/1000000)⟩, ⟨378, true, (68269/500000)⟩, ⟨569, true, (29043/200000)⟩, ⟨469, true, (138063/500000)⟩, ⟨368, true, (101923/1000000)⟩, ⟨346, false, (107913/250000)⟩, ⟨678, true, (20011/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [31, 50, 10, 114, 94, 56], ⟨146, false, (251393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [32, 51, 11, 115, 84, 24, 103], ⟨168, false, (151211/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [92, 44, 115, 62, 76, 71, 119], ⟨67, true, (27619/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 106, 53, 108, 127, 126, 125], ⟨27, true, (31851/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [3, 107, 54, 109, 104, 123], ⟨47, false, (199263/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [4, 108, 55, 110, 125, 104, 53], ⟨57, false, (6931/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [5, 109, 56, 111, 5], ⟨467, false, (158393/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [6, 110, 57, 112, 114, 28], ⟨157, true, (58171/500000)⟩⟩]
def state88 : List Endpoint := [⟨157, true, (58171/500000)⟩, ⟨467, false, (158393/500000)⟩, ⟨57, false, (6931/25000)⟩, ⟨47, false, (199263/500000)⟩, ⟨27, true, (31851/250000)⟩, ⟨67, true, (27619/200000)⟩, ⟨168, false, (151211/500000)⟩, ⟨146, false, (251393/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨157, true, (58171/500000)⟩, ⟨467, false, (158393/500000)⟩, ⟨57, false, (6931/25000)⟩, ⟨47, false, (199263/500000)⟩, ⟨27, true, (31851/250000)⟩, ⟨67, true, (27619/200000)⟩, ⟨168, false, (151211/500000)⟩, ⟨146, false, (251393/500000)⟩, ⟨126, true, (46871/250000)⟩, ⟨16, true, (192677/1000000)⟩, ⟨378, true, (68269/500000)⟩, ⟨569, true, (29043/200000)⟩, ⟨469, true, (138063/500000)⟩, ⟨368, true, (101923/1000000)⟩, ⟨346, false, (107913/250000)⟩, ⟨678, true, (20011/125000)⟩, ⟨567, true, (212487/1000000)⟩, ⟨347, true, (94531/250000)⟩, ⟨267, true, (115813/1000000)⟩, ⟨257, true, (58571/200000)⟩, ⟨236, true, (69371/500000)⟩, ⟨579, true, (13033/125000)⟩, ⟨456, true, (175939/1000000)⟩, ⟨145, false, (53449/125000)⟩, ⟨13, true, (86471/200000)⟩, ⟨489, true, (205503/1000000)⟩, ⟨468, true, (139037/500000)⟩, ⟨169, true, (162493/500000)⟩, ⟨149, false, (432619/1000000)⟩, ⟨148, true, (274939/500000)⟩, ⟨146, true, (10787/25000)⟩, ⟨134, true, (71551/125000)⟩, ⟨128, true, (98183/200000)⟩, ⟨247, true, (28361/62500)⟩, ⟨89, true, (582077/1000000)⟩, ⟨18, true, (44339/100000)⟩, ⟨14, true, (512787/1000000)⟩, ⟨39, true, (137079/250000)⟩, ⟨379, true, (37867/125000)⟩, ⟨69, true, (206549/1000000)⟩, ⟨234, true, (265931/1000000)⟩, ⟨679, true, (3361/25000)⟩, ⟨279, true, (170629/1000000)⟩, ⟨346, true, (118169/500000)⟩, ⟨57, true, (182807/1000000)⟩, ⟨478, true, (181939/500000)⟩, ⟨467, true, (6137/25000)⟩, ⟨149, true, (42021/200000)⟩, ⟨47, true, (28577/100000)⟩, ⟨138, true, (10543/62500)⟩, ⟨168, true, (15971/100000)⟩, ⟨268, true, (145041/1000000)⟩, ⟨359, true, (34821/200000)⟩, ⟨358, true, (6773/62500)⟩, ⟨124, true, (357573/500000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (118128148443/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 38, 41, 43, 45, 46, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 63, 67, 68, 72, 74, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [7, 77, 46, 79, 47, 27], ⟨179, true, (3959/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [61, 77, 46, 80, 37, 36], ⟨17, true, (13477/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [62, 78, 47, 81, 56, 34], ⟨127, true, (169991/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [63, 79, 48, 82, 89, 65, 56], ⟨357, false, (581911/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [64, 80, 49, 83, 35, 53], ⟨137, true, (20891/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [65, 81, 50, 84, 48, 87, 18], ⟨367, true, (5723/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [66, 82, 51, 85, 31, 65], ⟨789, false, (55601/125000)⟩⟩, ⟨.polynomial 69, [55, 5, 86], ⟨14, true, (25677/50000)⟩⟩]
def state89 : List Endpoint := [⟨14, true, (25677/50000)⟩, ⟨789, false, (55601/125000)⟩, ⟨367, true, (5723/50000)⟩, ⟨137, true, (20891/200000)⟩, ⟨357, false, (581911/1000000)⟩, ⟨127, true, (169991/1000000)⟩, ⟨17, true, (13477/100000)⟩, ⟨179, true, (3959/40000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 72, [17, 100, 58], ⟨18, true, (445387/1000000)⟩⟩, ⟨.polynomial 73, [14, 101, 24], ⟨78, true, (391183/1000000)⟩⟩, ⟨.polynomial 75, [30, 18, 92], ⟨123, true, (209613/500000)⟩⟩, ⟨.polynomial 124, [44, 8, 90], ⟨124, true, (716767/1000000)⟩⟩, ⟨.polynomial 124, [80, 9, 91], ⟨247, false, (105171/200000)⟩⟩, ⟨.polynomial 128, [101, 31, 59], ⟨247, true, (454293/1000000)⟩⟩, ⟨.polynomial 135, [102, 101, 26], ⟨249, true, (231063/500000)⟩⟩, ⟨.polynomial 109, [34, 12, 15], ⟨125, true, (144797/250000)⟩⟩]
def state90 : List Endpoint := [⟨125, true, (144797/250000)⟩, ⟨249, true, (231063/500000)⟩, ⟨247, true, (454293/1000000)⟩, ⟨247, false, (105171/200000)⟩, ⟨124, true, (716767/1000000)⟩, ⟨123, true, (209613/500000)⟩, ⟨78, true, (391183/1000000)⟩, ⟨18, true, (445387/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 77, [24, 67, 66], ⟨128, true, (98447/200000)⟩⟩, ⟨.polynomial 78, [14, 59, 16], ⟨129, true, (87919/200000)⟩⟩, ⟨.polynomial 110, [36, 69, 33], ⟨278, true, (210471/500000)⟩⟩, ⟨.polynomial 1, [36, 14, 98], ⟨134, true, (575579/1000000)⟩⟩, ⟨.polynomial 143, [15, 58, 19], ⟨139, true, (253183/500000)⟩⟩, ⟨.polynomial 80, [21, 37, 98], ⟨156, true, (421829/1000000)⟩⟩, ⟨.polynomial 81, [99, 21, 63], ⟨169, true, (65283/200000)⟩⟩, ⟨.polynomial 111, [121, 7, 120, 112, 91], ⟨25, true, (232701/1000000)⟩⟩]
def state91 : List Endpoint := [⟨25, true, (232701/1000000)⟩, ⟨169, true, (65283/200000)⟩, ⟨156, true, (421829/1000000)⟩, ⟨139, true, (253183/500000)⟩, ⟨134, true, (575579/1000000)⟩, ⟨278, true, (210471/500000)⟩, ⟨129, true, (87919/200000)⟩, ⟨128, true, (98447/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 82, [122, 6, 121, 9, 92], ⟨29, true, (104979/500000)⟩⟩, ⟨.polynomial 84, [13, 43, 113, 22, 12], ⟨126, true, (93961/500000)⟩⟩, ⟨.polynomial 112, [112, 75, 111, 109, 89], ⟨358, true, (21769/200000)⟩⟩, ⟨.polynomial 113, [125, 74, 19, 12, 95], ⟨49, true, (187577/500000)⟩⟩, ⟨.polynomial 86, [68, 57, 16, 113, 91], ⟨248, true, (269873/1000000)⟩⟩, ⟨.polynomial 136, [117, 76, 14, 59, 97], ⟨469, true, (277541/1000000)⟩⟩, ⟨.polynomial 114, [125, 51, 74, 82, 26], ⟨59, true, (174371/1000000)⟩⟩, ⟨.polynomial 10, [117, 109, 114, 111, 54], ⟨359, true, (10993/62500)⟩⟩]
def state92 : List Endpoint := [⟨359, true, (10993/62500)⟩, ⟨59, true, (174371/1000000)⟩, ⟨469, true, (277541/1000000)⟩, ⟨248, true, (269873/1000000)⟩, ⟨49, true, (187577/500000)⟩, ⟨358, true, (21769/200000)⟩, ⟨126, true, (93961/500000)⟩, ⟨29, true, (104979/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨359, true, (10993/62500)⟩, ⟨59, true, (174371/1000000)⟩, ⟨469, true, (277541/1000000)⟩, ⟨248, true, (269873/1000000)⟩, ⟨49, true, (187577/500000)⟩, ⟨358, true, (21769/200000)⟩, ⟨126, true, (93961/500000)⟩, ⟨29, true, (104979/500000)⟩, ⟨25, true, (232701/1000000)⟩, ⟨169, true, (65283/200000)⟩, ⟨156, true, (421829/1000000)⟩, ⟨139, true, (253183/500000)⟩, ⟨134, true, (575579/1000000)⟩, ⟨278, true, (210471/500000)⟩, ⟨129, true, (87919/200000)⟩, ⟨128, true, (98447/200000)⟩, ⟨249, true, (231063/500000)⟩, ⟨247, true, (454293/1000000)⟩, ⟨247, false, (105171/200000)⟩, ⟨124, true, (716767/1000000)⟩, ⟨123, true, (209613/500000)⟩, ⟨78, true, (391183/1000000)⟩, ⟨18, true, (445387/1000000)⟩, ⟨14, true, (25677/50000)⟩, ⟨789, false, (55601/125000)⟩, ⟨367, true, (5723/50000)⟩, ⟨467, false, (158393/500000)⟩, ⟨57, false, (6931/25000)⟩, ⟨47, false, (199263/500000)⟩, ⟨27, true, (31851/250000)⟩, ⟨67, true, (27619/200000)⟩, ⟨168, false, (151211/500000)⟩, ⟨146, false, (251393/500000)⟩, ⟨16, true, (192677/1000000)⟩, ⟨378, true, (68269/500000)⟩, ⟨569, true, (29043/200000)⟩, ⟨368, true, (101923/1000000)⟩, ⟨346, false, (107913/250000)⟩, ⟨678, true, (20011/125000)⟩, ⟨567, true, (212487/1000000)⟩, ⟨267, true, (115813/1000000)⟩, ⟨257, true, (58571/200000)⟩, ⟨236, true, (69371/500000)⟩, ⟨579, true, (13033/125000)⟩, ⟨456, true, (175939/1000000)⟩, ⟨13, true, (86471/200000)⟩, ⟨468, true, (139037/500000)⟩, ⟨149, false, (432619/1000000)⟩, ⟨148, true, (274939/500000)⟩, ⟨146, true, (10787/25000)⟩, ⟨89, true, (582077/1000000)⟩, ⟨39, true, (137079/250000)⟩, ⟨69, true, (206549/1000000)⟩, ⟨478, true, (181939/500000)⟩, ⟨149, true, (42021/200000)⟩, ⟨138, true, (10543/62500)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 58, 60, 61, 62, 66, 69, 71, 77, 79, 81, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 88, [23, 77, 22, 80, 61], ⟨17, true, (67579/500000)⟩⟩, ⟨.polynomial 115, [13, 78, 56, 81, 62], ⟨137, true, (52451/500000)⟩⟩, ⟨.polynomial 116, [84, 80, 82, 12, 34], ⟨157, true, (58541/500000)⟩⟩, ⟨.polynomial 130, [83, 12, 57, 81, 35], ⟨179, true, (99239/1000000)⟩⟩, ⟨.polynomial 131, [93, 42, 44, 50, 30], ⟨268, true, (148657/1000000)⟩⟩, ⟨.polynomial 125, [88, 51, 41, 54, 42], ⟨168, true, (161793/1000000)⟩⟩, ⟨.polynomial 137, [34, 30, 97, 59, 27], ⟨479, false, (7333/20000)⟩⟩, ⟨.polynomial 117, [24, 84, 20, 87, 66], ⟨127, true, (42947/250000)⟩⟩]
def state93 : List Endpoint := [⟨127, true, (42947/250000)⟩, ⟨479, false, (7333/20000)⟩, ⟨168, true, (161793/1000000)⟩, ⟨268, true, (148657/1000000)⟩, ⟨179, true, (99239/1000000)⟩, ⟨157, true, (58541/500000)⟩, ⟨137, true, (52451/500000)⟩, ⟨17, true, (67579/500000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 117, [75, 67, 25, 85, 21], ⟨147, false, (150071/1000000)⟩⟩, ⟨.polynomial 126, [99, 57, 24, 95, 77], ⟨138, true, (85491/500000)⟩⟩, ⟨.polynomial 91, [26, 89, 24, 91, 57], ⟨259, true, (96921/500000)⟩⟩, ⟨.polynomial 145, [31, 103, 1, 107, 101, 44, 69], ⟨36, true, (99799/1000000)⟩⟩, ⟨.polynomial 92, [31, 103, 66, 41, 28, 11, 78], ⟨47, true, (28869/100000)⟩⟩, ⟨.polynomial 138, [95, 104, 92, 0, 94, 12, 40], ⟨149, true, (213011/1000000)⟩⟩, ⟨.polynomial 26, [26, 105, 94, 65, 12, 18, 86], ⟨347, true, (378841/1000000)⟩⟩, ⟨.polynomial 27, [64, 106, 93, 19, 95, 67, 87], ⟨467, true, (124053/500000)⟩⟩]
def state94 : List Endpoint := [⟨467, true, (124053/500000)⟩, ⟨347, true, (378841/1000000)⟩, ⟨149, true, (213011/1000000)⟩, ⟨47, true, (28869/100000)⟩, ⟨36, true, (99799/1000000)⟩, ⟨259, true, (96921/500000)⟩, ⟨138, true, (85491/500000)⟩, ⟨147, false, (150071/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 28, [96, 66, 93, 20, 64, 107, 88], ⟨478, true, (369057/1000000)⟩⟩, ⟨.polynomial 139, [111, 57, 61, 46, 110, 58, 35], ⟨56, true, (77879/500000)⟩⟩, ⟨.polynomial 95, [61, 63, 109, 102, 19, 16, 80], ⟨57, true, (184143/1000000)⟩⟩, ⟨.polynomial 96, [38, 55, 67, 61, 22, 102, 77], ⟨346, true, (239113/1000000)⟩⟩, ⟨.polynomial 99, [49, 6, 111, 39, 27, 100, 95], ⟨279, true, (171749/1000000)⟩⟩, ⟨.polynomial 132, [61, 7, 0, 70, 109, 101, 90], ⟨679, true, (136179/1000000)⟩⟩, ⟨.polynomial 119, [108, 28, 25, 105, 112, 71, 53], ⟨234, true, (273467/1000000)⟩⟩, ⟨.polynomial 140, [9, 18, 37, 69, 39, 17, 92], ⟨689, true, (72471/250000)⟩⟩]
def state95 : List Endpoint := [⟨689, true, (72471/250000)⟩, ⟨234, true, (273467/1000000)⟩, ⟨679, true, (136179/1000000)⟩, ⟨279, true, (171749/1000000)⟩, ⟨346, true, (239113/1000000)⟩, ⟨57, true, (184143/1000000)⟩, ⟨56, true, (77879/500000)⟩, ⟨478, true, (369057/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 120, [122, 33, 47, 112, 121, 26, 93], ⟨69, true, (20871/100000)⟩⟩, ⟨.polynomial 39, [120, 21, 109, 116, 70, 68, 99], ⟨379, true, (152997/500000)⟩⟩, ⟨.polynomial 41, [14, 119, 6], ⟨34, true, (53989/125000)⟩⟩, ⟨.polynomial 144, [72, 99, 38], ⟨39, true, (27947/50000)⟩⟩, ⟨.polynomial 43, [15, 27, 108], ⟨14, true, (32303/62500)⟩⟩, ⟨.polynomial 102, [10, 28, 26], ⟨15, true, (436383/1000000)⟩⟩, ⟨.polynomial 45, [63, 122, 24], ⟨18, true, (44747/100000)⟩⟩, ⟨.polynomial 103, [30, 103, 122], ⟨179, false, (151623/1000000)⟩⟩]
def state96 : List Endpoint := [⟨179, false, (151623/1000000)⟩, ⟨18, true, (44747/100000)⟩, ⟨15, true, (436383/1000000)⟩, ⟨14, true, (32303/62500)⟩, ⟨39, true, (27947/50000)⟩, ⟨34, true, (53989/125000)⟩, ⟨379, true, (152997/500000)⟩, ⟨69, true, (20871/100000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨179, false, (151623/1000000)⟩, ⟨18, true, (44747/100000)⟩, ⟨15, true, (436383/1000000)⟩, ⟨14, true, (32303/62500)⟩, ⟨39, true, (27947/50000)⟩, ⟨34, true, (53989/125000)⟩, ⟨379, true, (152997/500000)⟩, ⟨69, true, (20871/100000)⟩, ⟨689, true, (72471/250000)⟩, ⟨234, true, (273467/1000000)⟩, ⟨679, true, (136179/1000000)⟩, ⟨279, true, (171749/1000000)⟩, ⟨346, true, (239113/1000000)⟩, ⟨57, true, (184143/1000000)⟩, ⟨56, true, (77879/500000)⟩, ⟨478, true, (369057/1000000)⟩, ⟨467, true, (124053/500000)⟩, ⟨347, true, (378841/1000000)⟩, ⟨149, true, (213011/1000000)⟩, ⟨47, true, (28869/100000)⟩, ⟨36, true, (99799/1000000)⟩, ⟨259, true, (96921/500000)⟩, ⟨138, true, (85491/500000)⟩, ⟨147, false, (150071/1000000)⟩, ⟨127, true, (42947/250000)⟩, ⟨479, false, (7333/20000)⟩, ⟨168, true, (161793/1000000)⟩, ⟨268, true, (148657/1000000)⟩, ⟨179, true, (99239/1000000)⟩, ⟨157, true, (58541/500000)⟩, ⟨137, true, (52451/500000)⟩, ⟨17, true, (67579/500000)⟩, ⟨359, true, (10993/62500)⟩, ⟨469, true, (277541/1000000)⟩, ⟨358, true, (21769/200000)⟩, ⟨126, true, (93961/500000)⟩, ⟨25, true, (232701/1000000)⟩, ⟨247, true, (454293/1000000)⟩, ⟨78, true, (391183/1000000)⟩, ⟨789, false, (55601/125000)⟩, ⟨367, true, (5723/50000)⟩, ⟨47, false, (199263/500000)⟩, ⟨27, true, (31851/250000)⟩, ⟨67, true, (27619/200000)⟩, ⟨146, false, (251393/500000)⟩, ⟨16, true, (192677/1000000)⟩, ⟨378, true, (68269/500000)⟩, ⟨569, true, (29043/200000)⟩, ⟨678, true, (20011/125000)⟩, ⟨567, true, (212487/1000000)⟩, ⟨267, true, (115813/1000000)⟩, ⟨257, true, (58571/200000)⟩, ⟨236, true, (69371/500000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨37, false, (21107721783/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨349, true, (70589669367/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 38, 40, 49, 53, 56, 57, 60, 61, 62, 64, 65, 66, 67, 70, 71, 72, 73, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 141, [89, 7, 8], ⟨89, true, (295797/500000)⟩⟩, ⟨.polynomial 46, [53, 36, 81], ⟨123, true, (26229/62500)⟩⟩, ⟨.polynomial 47, [39, 26, 79], ⟨124, true, (719081/1000000)⟩⟩, ⟨.polynomial 47, [69, 27, 80], ⟨247, false, (262029/500000)⟩⟩, ⟨.polynomial 134, [90, 54, 20], ⟨247, true, (456919/1000000)⟩⟩, ⟨.polynomial 48, [91, 90, 38], ⟨249, true, (463541/1000000)⟩⟩, ⟨.polynomial 104, [57, 30, 35], ⟨125, true, (23269/40000)⟩⟩, ⟨.polynomial 51, [57, 34, 55], ⟨278, true, (212279/500000)⟩⟩]
def state97 : List Endpoint := [⟨278, true, (212279/500000)⟩, ⟨125, true, (23269/40000)⟩, ⟨249, true, (463541/1000000)⟩, ⟨247, true, (456919/1000000)⟩, ⟨247, false, (262029/500000)⟩, ⟨124, true, (719081/1000000)⟩, ⟨123, true, (26229/62500)⟩, ⟨89, true, (295797/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 52, [25, 38, 85], ⟨134, true, (576743/1000000)⟩⟩, ⟨.polynomial 54, [86, 25, 84], ⟨146, true, (217053/500000)⟩⟩, ⟨.polynomial 55, [87, 25, 84], ⟨148, true, (555057/1000000)⟩⟩, ⟨.polynomial 105, [88, 36, 11], ⟨149, false, (425273/1000000)⟩⟩, ⟨.polynomial 122, [41, 61, 87], ⟨156, true, (422569/1000000)⟩⟩, ⟨.polynomial 57, [88, 41, 23], ⟨169, true, (164209/500000)⟩⟩, ⟨.polynomial 142, [105, 55], ⟨457, true, (170013/1000000)⟩⟩, ⟨.polynomial 63, [4, 59], ⟨468, true, (17641/62500)⟩⟩]
def state98 : List Endpoint := [⟨468, true, (17641/62500)⟩, ⟨457, true, (170013/1000000)⟩, ⟨169, true, (164209/500000)⟩, ⟨156, true, (422569/1000000)⟩, ⟨149, false, (425273/1000000)⟩, ⟨148, true, (555057/1000000)⟩, ⟨146, true, (217053/500000)⟩, ⟨134, true, (576743/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 123, [31, 55], ⟨489, true, (52147/250000)⟩⟩, ⟨.polynomial 107, [19], ⟨13, true, (436383/1000000)⟩⟩, ⟨.polynomial 65, [9], ⟨145, false, (423257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [92, 59, 62, 39, 110, 103, 4], ⟨456, true, (176171/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [90, 46, 109, 65, 116, 18, 107], ⟨236, true, (69521/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [90, 49, 109, 52, 57, 14, 42], ⟨257, true, (14949/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [91, 50, 110, 53, 115, 57, 107], ⟨267, true, (29061/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [92, 51, 111, 54, 28, 14, 105], ⟨347, true, (7617/20000)⟩⟩]
def state99 : List Endpoint := [⟨347, true, (7617/20000)⟩, ⟨267, true, (29061/250000)⟩, ⟨257, true, (14949/50000)⟩, ⟨236, true, (69521/500000)⟩, ⟨456, true, (176171/1000000)⟩, ⟨145, false, (423257/1000000)⟩, ⟨13, true, (436383/1000000)⟩, ⟨489, true, (52147/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [93, 52, 112, 55, 38, 11, 71], ⟨567, true, (215887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [92, 105, 60, 4, 17, 71, 99], ⟨678, true, (80929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [80, 66, 3, 5, 94, 79], ⟨346, false, (107789/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [93, 17, 62, 113, 114, 110, 49], ⟨368, true, (102193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [94, 18, 63, 114, 22, 46], ⟨469, true, (280201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [95, 19, 64, 115, 50, 107, 105], ⟨569, true, (148493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [96, 107, 54, 25, 117, 113, 52], ⟨378, true, (138169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [97, 108, 55, 26, 52, 109, 107], ⟨579, true, (13111/125000)⟩⟩]
def state100 : List Endpoint := [⟨579, true, (13111/125000)⟩, ⟨378, true, (138169/1000000)⟩, ⟨569, true, (148493/1000000)⟩, ⟨469, true, (280201/1000000)⟩, ⟨368, true, (102193/1000000)⟩, ⟨346, false, (107789/250000)⟩, ⟨678, true, (80929/500000)⟩, ⟨567, true, (215887/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨579, true, (13111/125000)⟩, ⟨378, true, (138169/1000000)⟩, ⟨569, true, (148493/1000000)⟩, ⟨469, true, (280201/1000000)⟩, ⟨368, true, (102193/1000000)⟩, ⟨346, false, (107789/250000)⟩, ⟨678, true, (80929/500000)⟩, ⟨567, true, (215887/1000000)⟩, ⟨347, true, (7617/20000)⟩, ⟨267, true, (29061/250000)⟩, ⟨257, true, (14949/50000)⟩, ⟨236, true, (69521/500000)⟩, ⟨456, true, (176171/1000000)⟩, ⟨145, false, (423257/1000000)⟩, ⟨13, true, (436383/1000000)⟩, ⟨489, true, (52147/250000)⟩, ⟨468, true, (17641/62500)⟩, ⟨169, true, (164209/500000)⟩, ⟨156, true, (422569/1000000)⟩, ⟨149, false, (425273/1000000)⟩, ⟨148, true, (555057/1000000)⟩, ⟨146, true, (217053/500000)⟩, ⟨134, true, (576743/1000000)⟩, ⟨247, true, (456919/1000000)⟩, ⟨247, false, (262029/500000)⟩, ⟨124, true, (719081/1000000)⟩, ⟨89, true, (295797/500000)⟩, ⟨18, true, (44747/100000)⟩, ⟨14, true, (32303/62500)⟩, ⟨39, true, (27947/50000)⟩, ⟨379, true, (152997/500000)⟩, ⟨69, true, (20871/100000)⟩, ⟨689, true, (72471/250000)⟩, ⟨234, true, (273467/1000000)⟩, ⟨679, true, (136179/1000000)⟩, ⟨279, true, (171749/1000000)⟩, ⟨346, true, (239113/1000000)⟩, ⟨57, true, (184143/1000000)⟩, ⟨56, true, (77879/500000)⟩, ⟨478, true, (369057/1000000)⟩, ⟨467, true, (124053/500000)⟩, ⟨149, true, (213011/1000000)⟩, ⟨47, true, (28869/100000)⟩, ⟨138, true, (85491/500000)⟩, ⟨147, false, (150071/1000000)⟩, ⟨127, true, (42947/250000)⟩, ⟨168, true, (161793/1000000)⟩, ⟨268, true, (148657/1000000)⟩, ⟨17, true, (67579/500000)⟩, ⟨359, true, (10993/62500)⟩, ⟨358, true, (21769/200000)⟩, ⟨78, true, (391183/1000000)⟩, ⟨27, true, (31851/250000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨189, false, (3298767651/5000000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨289, false, (16464047431/20000000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 54, 55, 56, 58, 59, 63, 64, 66, 70, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [24, 40, 9, 84, 92, 28, 48], ⟨16, true, (194497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [25, 41, 10, 85, 26, 46], ⟨126, true, (47497/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [26, 42, 11, 86, 68, 46], ⟨146, false, (500511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [27, 43, 12, 87, 58, 23, 76], ⟨168, false, (298631/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,7, true⟩, [66, 36, 87, 51, 56, 55, 90], ⟨67, true, (138801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 79, 45, 81, 98, 97, 96], ⟨27, true, (3189/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [3, 80, 46, 82, 78, 94], ⟨47, false, (198669/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [4, 81, 47, 83, 96, 78, 45], ⟨57, false, (55113/200000)⟩⟩]
def state101 : List Endpoint := [⟨57, false, (55113/200000)⟩, ⟨47, false, (198669/500000)⟩, ⟨27, true, (3189/25000)⟩, ⟨67, true, (138801/1000000)⟩, ⟨168, false, (298631/1000000)⟩, ⟨146, false, (500511/1000000)⟩, ⟨126, true, (47497/250000)⟩, ⟨16, true, (194497/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [5, 82, 48, 84, 5], ⟨467, false, (314511/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [6, 83, 49, 85, 87, 27], ⟨157, true, (14719/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [7, 84, 50, 86, 51, 27], ⟨179, true, (50301/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [69, 84, 50, 87, 39, 38], ⟨17, true, (67959/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [70, 85, 51, 88, 94, 72, 62], ⟨357, false, (145461/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [71, 86, 52, 89, 35, 56], ⟨137, true, (105389/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [72, 87, 53, 90, 50, 93, 18], ⟨367, true, (114889/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [73, 88, 54, 91, 30, 72], ⟨789, false, (444373/1000000)⟩⟩]
def state102 : List Endpoint := [⟨789, false, (444373/1000000)⟩, ⟨367, true, (114889/1000000)⟩, ⟨137, true, (105389/1000000)⟩, ⟨357, false, (145461/250000)⟩, ⟨17, true, (67959/500000)⟩, ⟨179, true, (50301/500000)⟩, ⟨157, true, (14719/125000)⟩, ⟨467, false, (314511/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 69, [58, 4, 92], ⟨14, true, (64701/125000)⟩⟩, ⟨.polynomial 72, [16, 104, 63], ⟨18, true, (44929/100000)⟩⟩, ⟨.polynomial 73, [13, 105, 24], ⟨78, true, (393659/1000000)⟩⟩, ⟨.polynomial 124, [42, 64, 95], ⟨124, true, (721707/1000000)⟩⟩, ⟨.polynomial 128, [104, 29, 60], ⟨247, true, (9147/20000)⟩⟩, ⟨.polynomial 135, [105, 104, 24], ⟨249, true, (466201/1000000)⟩⟩, ⟨.polynomial 77, [20, 69, 68], ⟨128, true, (250219/500000)⟩⟩, ⟨.polynomial 78, [68, 58, 12], ⟨129, true, (444139/1000000)⟩⟩]
def state103 : List Endpoint := [⟨129, true, (444139/1000000)⟩, ⟨128, true, (250219/500000)⟩, ⟨249, true, (466201/1000000)⟩, ⟨247, true, (9147/20000)⟩, ⟨124, true, (721707/1000000)⟩, ⟨78, true, (393659/1000000)⟩, ⟨18, true, (44929/100000)⟩, ⟨14, true, (64701/125000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 110, [33, 71, 30], ⟨278, true, (426759/1000000)⟩⟩, ⟨.polynomial 1, [33, 11, 101], ⟨134, true, (579239/1000000)⟩⟩, ⟨.polynomial 143, [12, 56, 15], ⟨139, true, (102397/200000)⟩⟩, ⟨.polynomial 80, [17, 34, 101], ⟨156, true, (426639/1000000)⟩⟩, ⟨.polynomial 81, [102, 17, 62], ⟨169, true, (329781/1000000)⟩⟩, ⟨.polynomial 82, [122, 5, 121, 7, 95], ⟨29, true, (42409/200000)⟩⟩, ⟨.polynomial 84, [10, 39, 114, 75, 54], ⟨126, true, (190571/1000000)⟩⟩, ⟨.polynomial 112, [113, 74, 112, 111, 92], ⟨358, true, (54627/500000)⟩⟩]
def state104 : List Endpoint := [⟨358, true, (54627/500000)⟩, ⟨126, true, (190571/1000000)⟩, ⟨29, true, (42409/200000)⟩, ⟨169, true, (329781/1000000)⟩, ⟨156, true, (426639/1000000)⟩, ⟨139, true, (102397/200000)⟩, ⟨134, true, (579239/1000000)⟩, ⟨278, true, (426759/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨358, true, (54627/500000)⟩, ⟨126, true, (190571/1000000)⟩, ⟨29, true, (42409/200000)⟩, ⟨169, true, (329781/1000000)⟩, ⟨156, true, (426639/1000000)⟩, ⟨139, true, (102397/200000)⟩, ⟨134, true, (579239/1000000)⟩, ⟨278, true, (426759/1000000)⟩, ⟨129, true, (444139/1000000)⟩, ⟨128, true, (250219/500000)⟩, ⟨249, true, (466201/1000000)⟩, ⟨247, true, (9147/20000)⟩, ⟨124, true, (721707/1000000)⟩, ⟨78, true, (393659/1000000)⟩, ⟨18, true, (44929/100000)⟩, ⟨14, true, (64701/125000)⟩, ⟨789, false, (444373/1000000)⟩, ⟨367, true, (114889/1000000)⟩, ⟨357, false, (145461/250000)⟩, ⟨467, false, (314511/1000000)⟩, ⟨57, false, (55113/200000)⟩, ⟨47, false, (198669/500000)⟩, ⟨27, true, (3189/25000)⟩, ⟨168, false, (298631/1000000)⟩, ⟨146, false, (500511/1000000)⟩, ⟨16, true, (194497/1000000)⟩, ⟨579, true, (13111/125000)⟩, ⟨378, true, (138169/1000000)⟩, ⟨569, true, (148493/1000000)⟩, ⟨368, true, (102193/1000000)⟩, ⟨346, false, (107789/250000)⟩, ⟨678, true, (80929/500000)⟩, ⟨567, true, (215887/1000000)⟩, ⟨267, true, (29061/250000)⟩, ⟨257, true, (14949/50000)⟩, ⟨236, true, (69521/500000)⟩, ⟨456, true, (176171/1000000)⟩, ⟨145, false, (423257/1000000)⟩, ⟨13, true, (436383/1000000)⟩, ⟨468, true, (17641/62500)⟩, ⟨149, false, (425273/1000000)⟩, ⟨148, true, (555057/1000000)⟩, ⟨146, true, (217053/500000)⟩, ⟨247, false, (262029/500000)⟩, ⟨89, true, (295797/500000)⟩, ⟨39, true, (27947/50000)⟩, ⟨69, true, (20871/100000)⟩, ⟨234, true, (273467/1000000)⟩, ⟨57, true, (184143/1000000)⟩, ⟨478, true, (369057/1000000)⟩, ⟨149, true, (213011/1000000)⟩, ⟨138, true, (85491/500000)⟩, ⟨359, true, (10993/62500)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 51, 52, 53, 56, 58, 61, 63, 65, 69, 71, 73, 75, 81, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 113, [91, 50, 15, 10, 64], ⟨49, true, (381239/1000000)⟩⟩, ⟨.polynomial 86, [48, 42, 13, 80, 61], ⟨248, true, (4336/15625)⟩⟩, ⟨.polynomial 136, [84, 52, 12, 44, 66], ⟨469, true, (56333/200000)⟩⟩, ⟨.polynomial 114, [91, 29, 51, 55, 21], ⟨59, true, (22009/125000)⟩⟩, ⟨.polynomial 10, [84, 77, 82, 79, 41], ⟨359, true, (177689/1000000)⟩⟩, ⟨.polynomial 88, [20, 76, 19, 79, 62], ⟨17, true, (136281/1000000)⟩⟩, ⟨.polynomial 115, [12, 77, 57, 80, 63], ⟨137, true, (105741/1000000)⟩⟩, ⟨.polynomial 116, [83, 79, 81, 11, 31], ⟨157, true, (29627/250000)⟩⟩]
def state105 : List Endpoint := [⟨157, true, (29627/250000)⟩, ⟨137, true, (105741/1000000)⟩, ⟨17, true, (136281/1000000)⟩, ⟨359, true, (177689/1000000)⟩, ⟨59, true, (22009/125000)⟩, ⟨469, true, (56333/200000)⟩, ⟨248, true, (4336/15625)⟩, ⟨49, true, (381239/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 130, [82, 11, 58, 80, 32], ⟨179, true, (12607/125000)⟩⟩, ⟨.polynomial 131, [91, 40, 42, 48, 28], ⟨268, true, (152183/1000000)⟩⟩, ⟨.polynomial 125, [87, 49, 39, 52, 40], ⟨168, true, (81887/500000)⟩⟩, ⟨.polynomial 137, [32, 27, 95, 60, 24], ⟨479, false, (361339/1000000)⟩⟩, ⟨.polynomial 117, [23, 83, 19, 86, 68], ⟨127, true, (173529/1000000)⟩⟩, ⟨.polynomial 117, [75, 69, 24, 84, 20], ⟨147, false, (147359/1000000)⟩⟩, ⟨.polynomial 126, [97, 55, 23, 93, 77], ⟨138, true, (86589/500000)⟩⟩, ⟨.polynomial 91, [25, 88, 23, 90, 55], ⟨259, true, (7963/40000)⟩⟩]
def state106 : List Endpoint := [⟨259, true, (7963/40000)⟩, ⟨138, true, (86589/500000)⟩, ⟨147, false, (147359/1000000)⟩, ⟨127, true, (173529/1000000)⟩, ⟨479, false, (361339/1000000)⟩, ⟨168, true, (81887/500000)⟩, ⟨268, true, (152183/1000000)⟩, ⟨179, true, (12607/125000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 92, [28, 100, 66, 38, 26, 10, 77], ⟨47, true, (146139/500000)⟩⟩, ⟨.polynomial 138, [93, 101, 90, 0, 92, 11, 37], ⟨149, true, (43179/200000)⟩⟩, ⟨.polynomial 26, [24, 102, 92, 63, 11, 17, 85], ⟨347, true, (384861/1000000)⟩⟩, ⟨.polynomial 27, [61, 103, 91, 18, 93, 65, 86], ⟨467, true, (15673/62500)⟩⟩, ⟨.polynomial 28, [94, 64, 91, 19, 61, 104, 87], ⟨478, true, (187073/500000)⟩⟩, ⟨.polynomial 139, [108, 54, 57, 43, 107, 55, 64], ⟨56, true, (157717/1000000)⟩⟩, ⟨.polynomial 95, [48, 60, 106, 100, 18, 15, 80], ⟨57, true, (92819/500000)⟩⟩, ⟨.polynomial 96, [35, 52, 64, 58, 21, 100, 78], ⟨346, true, (242257/1000000)⟩⟩]
def state107 : List Endpoint := [⟨346, true, (242257/1000000)⟩, ⟨57, true, (92819/500000)⟩, ⟨56, true, (157717/1000000)⟩, ⟨478, true, (187073/500000)⟩, ⟨467, true, (15673/62500)⟩, ⟨347, true, (384861/1000000)⟩, ⟨149, true, (43179/200000)⟩, ⟨47, true, (146139/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 99, [46, 6, 108, 36, 26, 98, 94], ⟨279, true, (173347/1000000)⟩⟩, ⟨.polynomial 132, [58, 7, 0, 67, 106, 99, 89], ⟨679, true, (34543/250000)⟩⟩, ⟨.polynomial 119, [105, 27, 24, 103, 109, 68, 49], ⟨234, true, (140479/500000)⟩⟩, ⟨.polynomial 140, [9, 17, 35, 66, 37, 16, 91], ⟨689, true, (59471/200000)⟩⟩, ⟨.polynomial 120, [119, 31, 43, 109, 118, 25, 92], ⟨69, true, (105433/500000)⟩⟩, ⟨.polynomial 39, [117, 20, 107, 113, 67, 55, 98], ⟨379, true, (966/3125)⟩⟩, ⟨.polynomial 144, [68, 97, 35], ⟨39, true, (568587/1000000)⟩⟩, ⟨.polynomial 43, [14, 25, 105], ⟨14, true, (521559/1000000)⟩⟩]
def state108 : List Endpoint := [⟨14, true, (521559/1000000)⟩, ⟨39, true, (568587/1000000)⟩, ⟨379, true, (966/3125)⟩, ⟨69, true, (105433/500000)⟩, ⟨689, true, (59471/200000)⟩, ⟨234, true, (140479/500000)⟩, ⟨679, true, (34543/250000)⟩, ⟨279, true, (173347/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨14, true, (521559/1000000)⟩, ⟨39, true, (568587/1000000)⟩, ⟨379, true, (966/3125)⟩, ⟨69, true, (105433/500000)⟩, ⟨689, true, (59471/200000)⟩, ⟨234, true, (140479/500000)⟩, ⟨679, true, (34543/250000)⟩, ⟨279, true, (173347/1000000)⟩, ⟨346, true, (242257/1000000)⟩, ⟨57, true, (92819/500000)⟩, ⟨56, true, (157717/1000000)⟩, ⟨478, true, (187073/500000)⟩, ⟨467, true, (15673/62500)⟩, ⟨347, true, (384861/1000000)⟩, ⟨149, true, (43179/200000)⟩, ⟨47, true, (146139/500000)⟩, ⟨259, true, (7963/40000)⟩, ⟨138, true, (86589/500000)⟩, ⟨147, false, (147359/1000000)⟩, ⟨127, true, (173529/1000000)⟩, ⟨479, false, (361339/1000000)⟩, ⟨168, true, (81887/500000)⟩, ⟨268, true, (152183/1000000)⟩, ⟨179, true, (12607/125000)⟩, ⟨157, true, (29627/250000)⟩, ⟨137, true, (105741/1000000)⟩, ⟨17, true, (136281/1000000)⟩, ⟨359, true, (177689/1000000)⟩, ⟨469, true, (56333/200000)⟩, ⟨358, true, (54627/500000)⟩, ⟨126, true, (190571/1000000)⟩, ⟨247, true, (9147/20000)⟩, ⟨367, true, (114889/1000000)⟩, ⟨146, false, (500511/1000000)⟩, ⟨16, true, (194497/1000000)⟩, ⟨378, true, (138169/1000000)⟩, ⟨569, true, (148493/1000000)⟩, ⟨678, true, (80929/500000)⟩, ⟨567, true, (215887/1000000)⟩, ⟨267, true, (29061/250000)⟩, ⟨236, true, (69521/500000)⟩, ⟨347, false, (553367/1000000)⟩, ⟨237, false, (249911/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨123, false, (283311279939/500000000000)⟩, ⟨234, false, (283311279939/500000000000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨18, false, (659821/1000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1392562933/5000000000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 43, 49, 56, 57, 59, 60, 63, 64, 65, 67, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 102, [9, 26, 24], ⟨15, true, (440427/1000000)⟩⟩, ⟨.polynomial 45, [35, 74, 22], ⟨18, true, (451271/1000000)⟩⟩, ⟨.polynomial 103, [28, 57, 74], ⟨179, false, (301/2000)⟩⟩, ⟨.polynomial 141, [76, 6, 7], ⟨89, true, (601221/1000000)⟩⟩, ⟨.polynomial 46, [44, 34, 69], ⟨123, true, (422613/1000000)⟩⟩, ⟨.polynomial 47, [36, 24, 67], ⟨124, true, (723879/1000000)⟩⟩, ⟨.polynomial 47, [58, 25, 68], ⟨247, false, (522317/1000000)⟩⟩, ⟨.polynomial 134, [77, 46, 19], ⟨247, true, (115003/250000)⟩⟩]
def state109 : List Endpoint := [⟨247, true, (115003/250000)⟩, ⟨247, false, (522317/1000000)⟩, ⟨124, true, (723879/1000000)⟩, ⟨123, true, (422613/1000000)⟩, ⟨89, true, (601221/1000000)⟩, ⟨179, false, (301/2000)⟩, ⟨18, true, (451271/1000000)⟩, ⟨15, true, (440427/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 48, [78, 77, 36], ⟨249, true, (93533/200000)⟩⟩, ⟨.polynomial 51, [48, 31, 46], ⟨278, true, (86057/200000)⟩⟩, ⟨.polynomial 52, [23, 35, 72], ⟨134, true, (291801/500000)⟩⟩, ⟨.polynomial 54, [73, 23, 71], ⟨146, true, (13649/31250)⟩⟩, ⟨.polynomial 55, [74, 23, 71], ⟨148, true, (280073/500000)⟩⟩, ⟨.polynomial 105, [75, 33, 10], ⟨149, false, (418839/1000000)⟩⟩, ⟨.polynomial 122, [38, 52, 74], ⟨156, true, (85479/200000)⟩⟩, ⟨.polynomial 57, [75, 38, 21], ⟨169, true, (83007/250000)⟩⟩]
def state110 : List Endpoint := [⟨169, true, (83007/250000)⟩, ⟨156, true, (85479/200000)⟩, ⟨149, false, (418839/1000000)⟩, ⟨148, true, (280073/500000)⟩, ⟨146, true, (13649/31250)⟩, ⟨134, true, (291801/500000)⟩, ⟨278, true, (86057/200000)⟩, ⟨249, true, (93533/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 63, [3, 49], ⟨468, true, (28609/100000)⟩⟩, ⟨.polynomial 107, [16], ⟨13, true, (440427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 39, 91, 52, 98, 13, 89], ⟨236, true, (69729/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [74, 42, 91, 45, 96, 49, 88], ⟨267, true, (29223/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [75, 43, 92, 46, 30, 5, 56], ⟨567, true, (219239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 86, 51, 2, 11, 56, 80], ⟨678, true, (3271/20000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, true⟩, [64, 54, 2, 3, 76, 63], ⟨346, false, (43041/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 11, 53, 93, 94, 90, 40], ⟨368, true, (25613/250000)⟩⟩]
def state111 : List Endpoint := [⟨368, true, (25613/250000)⟩, ⟨346, false, (43041/100000)⟩, ⟨678, true, (3271/20000)⟩, ⟨567, true, (219239/1000000)⟩, ⟨267, true, (29223/250000)⟩, ⟨236, true, (69729/500000)⟩, ⟨13, true, (440427/1000000)⟩, ⟨468, true, (28609/100000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [76, 12, 54, 94, 15, 38], ⟨469, true, (284389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 87, 44, 17, 41, 88, 86], ⟨579, true, (21101/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [19, 38, 6, 96, 104, 26, 52], ⟨16, true, (39323/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [20, 39, 7, 97, 21, 46], ⟨126, true, (192897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [21, 40, 8, 98, 80, 46], ⟨146, false, (62261/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 89, 41, 91, 108, 107, 106], ⟨27, true, (7983/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [1, 90, 42, 92, 105, 87, 40], ⟨57, false, (136891/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [2, 91, 43, 93, 2], ⟨467, false, (39011/125000)⟩⟩]
def state112 : List Endpoint := [⟨467, false, (39011/125000)⟩, ⟨57, false, (136891/500000)⟩, ⟨27, true, (7983/62500)⟩, ⟨146, false, (62261/125000)⟩, ⟨126, true, (192897/1000000)⟩, ⟨16, true, (39323/200000)⟩, ⟨579, true, (21101/200000)⟩, ⟨469, true, (284389/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨467, false, (39011/125000)⟩, ⟨57, false, (136891/500000)⟩, ⟨27, true, (7983/62500)⟩, ⟨146, false, (62261/125000)⟩, ⟨126, true, (192897/1000000)⟩, ⟨16, true, (39323/200000)⟩, ⟨579, true, (21101/200000)⟩, ⟨469, true, (284389/1000000)⟩, ⟨368, true, (25613/250000)⟩, ⟨346, false, (43041/100000)⟩, ⟨678, true, (3271/20000)⟩, ⟨567, true, (219239/1000000)⟩, ⟨267, true, (29223/250000)⟩, ⟨236, true, (69729/500000)⟩, ⟨13, true, (440427/1000000)⟩, ⟨468, true, (28609/100000)⟩, ⟨169, true, (83007/250000)⟩, ⟨156, true, (85479/200000)⟩, ⟨149, false, (418839/1000000)⟩, ⟨148, true, (280073/500000)⟩, ⟨146, true, (13649/31250)⟩, ⟨134, true, (291801/500000)⟩, ⟨247, true, (115003/250000)⟩, ⟨247, false, (522317/1000000)⟩, ⟨89, true, (601221/1000000)⟩, ⟨18, true, (451271/1000000)⟩, ⟨14, true, (521559/1000000)⟩, ⟨39, true, (568587/1000000)⟩, ⟨379, true, (966/3125)⟩, ⟨69, true, (105433/500000)⟩, ⟨234, true, (140479/500000)⟩, ⟨679, true, (34543/250000)⟩, ⟨279, true, (173347/1000000)⟩, ⟨346, true, (242257/1000000)⟩, ⟨57, true, (92819/500000)⟩, ⟨478, true, (187073/500000)⟩, ⟨467, true, (15673/62500)⟩, ⟨347, true, (384861/1000000)⟩, ⟨149, true, (43179/200000)⟩, ⟨47, true, (146139/500000)⟩, ⟨138, true, (86589/500000)⟩, ⟨127, true, (173529/1000000)⟩, ⟨168, true, (81887/500000)⟩, ⟨268, true, (152183/1000000)⟩, ⟨359, true, (177689/1000000)⟩, ⟨358, true, (54627/500000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨135, false, (21481/25000)⟩, ⟨134, false, (394423/500000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (3519/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (667933/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 51, 53, 54, 59, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [3, 60, 36, 62, 64, 17], ⟨157, true, (59613/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [4, 61, 37, 63, 39, 17], ⟨179, true, (3197/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [50, 61, 37, 64, 28, 27], ⟨17, true, (137117/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [51, 62, 38, 65, 71, 53, 48], ⟨357, false, (581787/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [52, 63, 39, 66, 25, 44], ⟨137, true, (53333/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [53, 64, 40, 67, 38, 70, 13], ⟨367, true, (115369/1000000)⟩⟩, ⟨.polynomial 69, [45, 3, 68], ⟨14, true, (104479/200000)⟩⟩, ⟨.polynomial 70, [81, 80, 22], ⟨48, true, (47209/100000)⟩⟩]
def state113 : List Endpoint := [⟨48, true, (47209/100000)⟩, ⟨14, true, (104479/200000)⟩, ⟨367, true, (115369/1000000)⟩, ⟨137, true, (53333/500000)⟩, ⟨357, false, (581787/1000000)⟩, ⟨17, true, (137117/1000000)⟩, ⟨179, true, (3197/31250)⟩, ⟨157, true, (59613/500000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 72, [13, 81, 50], ⟨18, true, (453389/1000000)⟩⟩, ⟨.polynomial 75, [22, 13, 74], ⟨123, true, (85071/200000)⟩⟩, ⟨.polynomial 76, [23, 22, 4], ⟨237, true, (371719/1000000)⟩⟩, ⟨.polynomial 124, [33, 52, 73], ⟨124, true, (726541/1000000)⟩⟩, ⟨.polynomial 128, [82, 24, 48], ⟨247, true, (23033/50000)⟩⟩, ⟨.polynomial 135, [83, 82, 20], ⟨249, true, (470389/1000000)⟩⟩, ⟨.polynomial 77, [18, 57, 56], ⟨128, true, (254427/500000)⟩⟩, ⟨.polynomial 78, [56, 47, 13], ⟨129, true, (22459/50000)⟩⟩]
def state114 : List Endpoint := [⟨129, true, (22459/50000)⟩, ⟨128, true, (254427/500000)⟩, ⟨249, true, (470389/1000000)⟩, ⟨247, true, (23033/50000)⟩, ⟨124, true, (726541/1000000)⟩, ⟨237, true, (371719/1000000)⟩, ⟨123, true, (85071/200000)⟩, ⟨18, true, (453389/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 110, [28, 59, 26], ⟨278, true, (3461/8000)⟩⟩, ⟨.polynomial 1, [54, 12, 79], ⟨134, true, (584527/1000000)⟩⟩, ⟨.polynomial 143, [13, 46, 16], ⟨139, true, (51809/100000)⟩⟩, ⟨.polynomial 80, [18, 30, 79], ⟨156, true, (86293/200000)⟩⟩, ⟨.polynomial 81, [80, 18, 51], ⟨169, true, (83369/250000)⟩⟩, ⟨.polynomial 82, [99, 5, 98, 7, 76], ⟨29, true, (107161/500000)⟩⟩, ⟨.polynomial 84, [10, 34, 92, 63, 45], ⟨126, true, (193493/1000000)⟩⟩, ⟨.polynomial 113, [101, 61, 16, 9, 78], ⟨49, true, (193931/500000)⟩⟩]
def state115 : List Endpoint := [⟨49, true, (193931/500000)⟩, ⟨126, true, (193493/1000000)⟩, ⟨29, true, (107161/500000)⟩, ⟨169, true, (83369/250000)⟩, ⟨156, true, (86293/200000)⟩, ⟨139, true, (51809/100000)⟩, ⟨134, true, (584527/1000000)⟩, ⟨278, true, (3461/8000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 86, [54, 43, 12, 91, 75], ⟨248, true, (142579/500000)⟩⟩, ⟨.polynomial 114, [100, 31, 59, 69, 21], ⟨59, true, (5557/31250)⟩⟩, ⟨.polynomial 88, [19, 85, 17, 88, 74], ⟨17, true, (68767/500000)⟩⟩, ⟨.polynomial 115, [9, 86, 67, 89, 75], ⟨137, true, (26699/250000)⟩⟩, ⟨.polynomial 116, [92, 88, 90, 8, 31], ⟨157, true, (23997/200000)⟩⟩, ⟨.polynomial 130, [91, 8, 67, 89, 32], ⟨179, true, (4103/40000)⟩⟩, ⟨.polynomial 131, [100, 40, 42, 45, 30], ⟨268, true, (155891/1000000)⟩⟩, ⟨.polynomial 125, [96, 46, 39, 51, 40], ⟨168, true, (165781/1000000)⟩⟩]
def state116 : List Endpoint := [⟨168, true, (165781/1000000)⟩, ⟨268, true, (155891/1000000)⟩, ⟨179, true, (4103/40000)⟩, ⟨157, true, (23997/200000)⟩, ⟨137, true, (26699/250000)⟩, ⟨17, true, (68767/500000)⟩, ⟨59, true, (5557/31250)⟩, ⟨248, true, (142579/500000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨168, true, (165781/1000000)⟩, ⟨268, true, (155891/1000000)⟩, ⟨179, true, (4103/40000)⟩, ⟨157, true, (23997/200000)⟩, ⟨137, true, (26699/250000)⟩, ⟨17, true, (68767/500000)⟩, ⟨59, true, (5557/31250)⟩, ⟨248, true, (142579/500000)⟩, ⟨49, true, (193931/500000)⟩, ⟨126, true, (193493/1000000)⟩, ⟨29, true, (107161/500000)⟩, ⟨169, true, (83369/250000)⟩, ⟨139, true, (51809/100000)⟩, ⟨134, true, (584527/1000000)⟩, ⟨278, true, (3461/8000)⟩, ⟨129, true, (22459/50000)⟩, ⟨128, true, (254427/500000)⟩, ⟨249, true, (470389/1000000)⟩, ⟨247, true, (23033/50000)⟩, ⟨124, true, (726541/1000000)⟩, ⟨237, true, (371719/1000000)⟩, ⟨123, true, (85071/200000)⟩, ⟨48, true, (47209/100000)⟩, ⟨57, false, (136891/500000)⟩, ⟨27, true, (7983/62500)⟩, ⟨16, true, (39323/200000)⟩, ⟨579, true, (21101/200000)⟩, ⟨368, true, (25613/250000)⟩, ⟨567, true, (219239/1000000)⟩, ⟨267, true, (29223/250000)⟩, ⟨236, true, (69729/500000)⟩, ⟨13, true, (440427/1000000)⟩, ⟨149, false, (418839/1000000)⟩, ⟨148, true, (280073/500000)⟩, ⟨146, true, (13649/31250)⟩, ⟨89, true, (601221/1000000)⟩, ⟨39, true, (568587/1000000)⟩, ⟨69, true, (105433/500000)⟩, ⟨234, true, (140479/500000)⟩, ⟨149, true, (43179/200000)⟩, ⟨128, false, (145909/200000)⟩, ⟨478, false, (473821/1000000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨139, false, (46851198953/68750000000)⟩, ⟨129, false, (2969895945607/5500000000000)⟩, ⟨127, false, (44497838511/200000000000)⟩, ⟨248, false, (566821209513/1000000000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨14, false, (659821/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (667933/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 33, 34, 37, 38, 40, 43, 44, 45, 46, 50, 51, 52, 56, 59, 61, 62, 70, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 111] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 117, [18, 51, 14, 54, 41], ⟨127, true, (17533/100000)⟩⟩, ⟨.polynomial 117, [46, 42, 19, 52, 15], ⟨147, false, (144649/1000000)⟩⟩, ⟨.polynomial 126, [64, 35, 18, 61, 48], ⟨138, true, (175393/1000000)⟩⟩, ⟨.polynomial 91, [20, 56, 18, 58, 35], ⟨259, true, (204183/1000000)⟩⟩, ⟨.polynomial 145, [25, 68, 1, 70, 66, 29, 44], ⟨36, true, (20329/200000)⟩⟩, ⟨.polynomial 92, [24, 68, 44, 29, 22, 10, 49], ⟨47, true, (296007/1000000)⟩⟩, ⟨.polynomial 138, [62, 69, 59, 0, 61, 11, 29], ⟨149, true, (109497/500000)⟩⟩, ⟨.polynomial 26, [20, 70, 61, 43, 11, 15, 55], ⟨347, true, (4893/12500)⟩⟩]
def state117 : List Endpoint := [⟨347, true, (4893/12500)⟩, ⟨149, true, (109497/500000)⟩, ⟨47, true, (296007/1000000)⟩, ⟨36, true, (20329/200000)⟩, ⟨259, true, (204183/1000000)⟩, ⟨138, true, (175393/1000000)⟩, ⟨147, false, (144649/1000000)⟩, ⟨127, true, (17533/100000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 27, [42, 71, 60, 16, 62, 45, 56], ⟨467, true, (25357/100000)⟩⟩, ⟨.polynomial 28, [63, 44, 60, 17, 42, 72, 57], ⟨478, true, (94843/250000)⟩⟩, ⟨.polynomial 146, [67, 27, 21, 48, 22, 71, 57], ⟨369, true, (235307/1000000)⟩⟩, ⟨.polynomial 95, [37, 42, 74, 69, 17, 15, 54], ⟨57, true, (93603/500000)⟩⟩, ⟨.polynomial 96, [31, 39, 45, 42, 19, 69, 52], ⟨346, true, (245457/1000000)⟩⟩, ⟨.polynomial 99, [37, 6, 76, 32, 23, 67, 63], ⟨279, true, (43751/250000)⟩⟩, ⟨.polynomial 132, [43, 7, 0, 48, 74, 68, 61], ⟨679, true, (140311/1000000)⟩⟩, ⟨.polynomial 41, [10, 80, 2], ⟨34, true, (220051/500000)⟩⟩]
def state118 : List Endpoint := [⟨34, true, (220051/500000)⟩, ⟨679, true, (140311/1000000)⟩, ⟨279, true, (43751/250000)⟩, ⟨346, true, (245457/1000000)⟩, ⟨57, true, (93603/500000)⟩, ⟨369, true, (235307/1000000)⟩, ⟨478, true, (94843/250000)⟩, ⟨467, true, (25357/100000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨34, true, (220051/500000)⟩, ⟨679, true, (140311/1000000)⟩, ⟨57, true, (93603/500000)⟩, ⟨369, true, (235307/1000000)⟩, ⟨478, true, (94843/250000)⟩, ⟨467, true, (25357/100000)⟩, ⟨347, true, (4893/12500)⟩, ⟨149, true, (109497/500000)⟩, ⟨47, true, (296007/1000000)⟩, ⟨259, true, (204183/1000000)⟩, ⟨138, true, (175393/1000000)⟩, ⟨147, false, (144649/1000000)⟩, ⟨127, true, (17533/100000)⟩, ⟨168, true, (165781/1000000)⟩, ⟨268, true, (155891/1000000)⟩, ⟨179, true, (4103/40000)⟩, ⟨157, true, (23997/200000)⟩, ⟨137, true, (26699/250000)⟩, ⟨17, true, (68767/500000)⟩, ⟨126, true, (193493/1000000)⟩, ⟨247, true, (23033/50000)⟩, ⟨237, true, (371719/1000000)⟩, ⟨48, true, (47209/100000)⟩, ⟨16, true, (39323/200000)⟩, ⟨567, true, (219239/1000000)⟩, ⟨236, true, (69729/500000)⟩, ⟨148, false, (659821/1000000)⟩, ⟨124, false, (394423/500000)⟩, ⟨19, false, (20887953397/55000000000)⟩, ⟨15, false, (14173614901/25000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (105577/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 34, 36, 38, 41, 44, 46, 58, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.polynomial 43, [8, 18, 33], ⟨14, true, (526541/1000000)⟩⟩, ⟨.polynomial 102, [3, 19, 17], ⟨15, true, (17789/40000)⟩⟩, ⟨.polynomial 45, [25, 44, 15], ⟨18, true, (113849/250000)⟩⟩, ⟨.polynomial 103, [21, 44, 18], ⟨19, true, (333109/1000000)⟩⟩, ⟨.polynomial 46, [29, 23, 40], ⟨123, true, (425951/1000000)⟩⟩, ⟨.polynomial 147, [30, 43, 8], ⟨239, true, (93553/200000)⟩⟩, ⟨.polynomial 47, [26, 18, 39], ⟨124, true, (72899/100000)⟩⟩, ⟨.polynomial 47, [34, 19, 40], ⟨247, false, (130129/250000)⟩⟩]
def state119 : List Endpoint := [⟨247, false, (130129/250000)⟩, ⟨124, true, (72899/100000)⟩, ⟨239, true, (93553/200000)⟩, ⟨123, true, (425951/1000000)⟩, ⟨19, true, (333109/1000000)⟩, ⟨18, true, (113849/250000)⟩, ⟨15, true, (17789/40000)⟩, ⟨14, true, (526541/1000000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 49, [27, 22, 21], ⟨128, true, (103033/200000)⟩⟩, ⟨.polynomial 52, [15, 26, 42], ⟨134, true, (147809/250000)⟩⟩, ⟨.polynomial 55, [43, 14, 40], ⟨148, true, (141343/250000)⟩⟩, ⟨.polynomial 122, [27, 35, 42], ⟨156, true, (13507/31250)⟩⟩, ⟨.polynomial 57, [43, 27, 13], ⟨169, true, (167943/500000)⟩⟩, ⟨.polynomial 107, [11], ⟨13, true, (17789/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [42, 29, 55, 32, 57, 33, 52], ⟨267, true, (14701/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,1, true⟩, [43, 30, 56, 33, 44, 47], ⟨157, false, (591/3125)⟩⟩]
def state120 : List Endpoint := [⟨157, false, (591/3125)⟩, ⟨267, true, (14701/125000)⟩, ⟨13, true, (17789/40000)⟩, ⟨169, true, (167943/500000)⟩, ⟨156, true, (13507/31250)⟩, ⟨148, true, (141343/250000)⟩, ⟨134, true, (147809/250000)⟩, ⟨128, true, (103033/200000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [8, 21, 1, 55, 60, 15, 34], ⟨16, true, (198913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [9, 22, 2, 56, 10, 29], ⟨126, true, (196037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [10, 23, 3, 57, 45, 29], ⟨146, false, (495513/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [0, 50, 24, 52, 54, 7], ⟨157, true, (120751/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [1, 51, 25, 53, 27, 7], ⟨179, true, (52071/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [47, 51, 25, 54, 20, 18], ⟨17, true, (138401/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,1, true⟩, [48, 52, 26, 55, 15, 13], ⟨127, true, (548/3125)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [49, 53, 27, 56, 13, 33], ⟨137, true, (54027/500000)⟩⟩]
def state121 : List Endpoint := [⟨137, true, (54027/500000)⟩, ⟨127, true, (548/3125)⟩, ⟨17, true, (138401/1000000)⟩, ⟨179, true, (52071/500000)⟩, ⟨157, true, (120751/1000000)⟩, ⟨146, false, (495513/1000000)⟩, ⟨126, true, (196037/1000000)⟩, ⟨16, true, (198913/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-220051/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-17789/40000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-47209/100000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-526541/1000000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-17789/40000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-333109/1000000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-93553/200000),[])]
def factor10 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-425951/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-204183/1000000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-141343/250000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-167943/500000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-198913/1000000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-196037/1000000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-371719/1000000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-52071/500000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-138401/1000000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-54027/500000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-120751/1000000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((591/3125),[])]
def factor26 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-548/3125),[])]
def factor27 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-14701/125000),[])]
def factor28 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93603/500000),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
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
  · have he := hb (⟨34, true, (220051/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((220051/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (17789/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((17789/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (47209/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((47209/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (526541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((526541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (17789/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((17789/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (333109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((333109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (93553/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((93553/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (425951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((425951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (204183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((204183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (141343/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((141343/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (167943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((167943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (198913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((198913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (196037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((196037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (371719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((371719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (52071/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((52071/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (138401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((138401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (54027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((54027/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (120751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((120751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (591/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((591/3125):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (548/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((548/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (14701/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((14701/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93603/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93603/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((129473/1000000),(652/3125)), ((141043/1000000),(319273/1000000)), ((68101/100000),(429477/500000)), ((678441/1000000),(96327/125000)), ((823909/1000000),(21481/25000)), ((708207/1000000),(368663/500000)), ((69251/200000),(94871/200000)), ((111239/500000),(174077/500000)), ((9891/40000),(298207/1000000)), ((59787/100000),(327127/500000)), ((425633/500000),1), ((12949/100000),(111737/500000)), ((50519/100000),(540521/1000000)), ((988001/1000000),1)]

def box0 : Box := [((129473/1000000),(271267/1000000)), ((141043/1000000),(406981/1000000)), ((337233/500000),(21481/25000)), ((120223/200000),(394423/500000)), ((667933/1000000),(21481/25000)), ((161763/250000),(394423/500000)), ((294547/1000000),(125651/250000)), ((221869/1000000),(416731/1000000)), ((35181/250000),(298207/1000000)), ((2477/5000),(139677/200000)), ((821233/1000000),1), ((5161/40000),(79189/250000)), ((83761/200000),(31657/55000)), ((183253/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129473/1000000)⟩, ⟨1,1,true,(141043/1000000)⟩, ⟨2,3,true,(115341/250000)⟩, ⟨3,0,false,(271267/1000000)⟩, ⟨3,2,true,(337233/500000)⟩, ⟨3,5,true,(161763/250000)⟩, ⟨4,3,true,(120223/200000)⟩, ⟨4,11,false,(79189/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129473/1000000),(3283/15625)), ((141043/1000000),(15659/40000)), ((337233/500000),(21481/25000)), ((120223/200000),(394423/500000)), ((337233/500000),(21481/25000)), ((708207/1000000),(394423/500000)), ((294547/1000000),(125651/250000)), ((221869/1000000),(416731/1000000)), ((35181/250000),(298207/1000000)), ((2477/5000),(139677/200000)), ((821233/1000000),1), ((12949/100000),(79189/250000)), ((50519/100000),(31657/55000)), ((183253/200000),1)]
def cutGroup1 : List Cut := [⟨5,0,false,(52461/200000)⟩, ⟨5,5,true,(328007/500000)⟩, ⟨6,4,true,(337233/500000)⟩, ⟨7,0,false,(3283/15625)⟩, ⟨7,5,true,(708207/1000000)⟩, ⟨7,12,true,(50519/100000)⟩, ⟨8,11,true,(12949/100000)⟩, ⟨9,1,false,(15659/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129473/1000000),(3283/15625)), ((141043/1000000),(319273/1000000)), ((68101/100000),(429477/500000)), ((678441/1000000),(96327/125000)), ((709373/1000000),(21481/25000)), ((708207/1000000),(394423/500000)), ((294547/1000000),(125651/250000)), ((221869/1000000),(416731/1000000)), ((35181/250000),(298207/1000000)), ((2477/5000),(139677/200000)), ((425633/500000),1), ((12949/100000),(111737/500000)), ((50519/100000),(31657/55000)), ((183253/200000),1)]
def cutGroup2 : List Cut := [⟨10,1,false,(319273/1000000)⟩, ⟨10,2,true,(68101/100000)⟩, ⟨11,4,true,(709373/1000000)⟩, ⟨12,2,false,(429477/500000)⟩, ⟨12,10,true,(425633/500000)⟩, ⟨13,3,true,(678441/1000000)⟩, ⟨13,11,false,(111737/500000)⟩, ⟨14,3,false,(96327/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((129473/1000000),(3283/15625)), ((141043/1000000),(319273/1000000)), ((68101/100000),(429477/500000)), ((678441/1000000),(96327/125000)), ((823909/1000000),(21481/25000)), ((708207/1000000),(368663/500000)), ((163619/500000),(94871/200000)), ((221869/1000000),(360163/1000000)), ((35181/250000),(298207/1000000)), ((2477/5000),(139677/200000)), ((425633/500000),1), ((12949/100000),(111737/500000)), ((50519/100000),(540521/1000000)), ((988001/1000000),1)]
def cutGroup3 : List Cut := [⟨14,4,true,(361009/500000)⟩, ⟨15,4,true,(823909/1000000)⟩, ⟨15,5,false,(368663/500000)⟩, ⟨15,12,false,(540521/1000000)⟩, ⟨15,13,true,(988001/1000000)⟩, ⟨16,7,false,(360163/1000000)⟩, ⟨17,6,true,(163619/500000)⟩, ⟨18,6,false,(94871/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129473/1000000),(3283/15625)), ((141043/1000000),(319273/1000000)), ((68101/100000),(429477/500000)), ((678441/1000000),(96327/125000)), ((823909/1000000),(21481/25000)), ((708207/1000000),(368663/500000)), ((2127/6250),(94871/200000)), ((221869/1000000),(174077/500000)), ((28461/125000),(298207/1000000)), ((69913/125000),(343979/500000)), ((425633/500000),1), ((12949/100000),(111737/500000)), ((50519/100000),(540521/1000000)), ((988001/1000000),1)]
def cutGroup4 : List Cut := [⟨18,7,false,(174077/500000)⟩, ⟨19,6,true,(2127/6250)⟩, ⟨20,9,true,(258889/500000)⟩, ⟨21,9,false,(27583/40000)⟩, ⟨22,8,true,(28461/125000)⟩, ⟨23,9,true,(556757/1000000)⟩, ⟨24,9,false,(343979/500000)⟩, ⟨25,9,true,(69913/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨26,8,true,(9891/40000)⟩, ⟨27,6,true,(69251/200000)⟩, ⟨28,9,false,(327127/500000)⟩, ⟨29,0,false,(652/3125)⟩, ⟨29,9,true,(59787/100000)⟩, ⟨30,7,true,(111239/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor31.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor31 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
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
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  exact coordinate_false p hbox hs hstate121


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmmp
