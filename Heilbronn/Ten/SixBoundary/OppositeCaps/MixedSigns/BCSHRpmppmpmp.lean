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

/-! The scalar contradiction of the BC/SH route Rpmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpmp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨169, false, (371374867742899/690250000000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (2888062958419/5500000000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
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
    cap_seed hs (0,2,8) true (2888062958419/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2888062958419/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (85552906496779/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((85552906496779/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,6,9⟩
def clause : Clause := [[(-1,[12, 169]), (1,[16, 129]), (-1,[19, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,1,6⟩
def clause : Clause := [[(-1,[29, 169]), (-1,[19, 269]), (1,[69, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 1 2 7 8 9
def clause : Clause := [[(-1,[278, 159]), (1,[789, 125]), (-1,[289, 157]), (-1,[279, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (6,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.1
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 60, 57], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [11, 57, 37], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [83, 61, 80, 63, 24], ⟨128, true, (148361/500000)⟩⟩, ⟨.polynomial 3, [84, 53, 81, 58, 11], ⟨29, true, (24731/200000)⟩⟩, ⟨.polynomial 4, [69, 63, 67, 65, 12], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 5, [66, 59, 65, 61, 3], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 6, [82, 53, 78, 55, 26], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 7, [84, 51, 81, 55, 25], ⟨346, true, (101499/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (101499/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨126, true, (105997/1000000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨29, true, (24731/200000)⟩, ⟨128, true, (148361/500000)⟩, ⟨247, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 54, 79, 55, 28], ⟨389, true, (25949/250000)⟩⟩, ⟨.polynomial 9, [84, 2, 81, 54, 28], ⟨138, true, (4017/20000)⟩⟩, ⟨.polynomial 10, [58, 49, 57, 50, 16], ⟨148, true, (110913/1000000)⟩⟩, ⟨.polynomial 11, [60, 40, 56, 49, 13], ⟨359, true, (13497/125000)⟩⟩, ⟨.polynomial 12, [93, 47, 80, 73, 19], ⟨14, true, (177819/500000)⟩⟩, ⟨.polynomial 13, [94, 38, 81, 7, 20], ⟨16, true, (19523/200000)⟩⟩, ⟨.polynomial 14, [95, 37, 82, 11, 21], ⟨18, true, (160759/1000000)⟩⟩, ⟨.polynomial 15, [0, 44, 83, 45, 30], ⟨189, true, (31671/250000)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (31671/250000)⟩, ⟨18, true, (160759/1000000)⟩, ⟨16, true, (19523/200000)⟩, ⟨14, true, (177819/500000)⟩, ⟨359, true, (13497/125000)⟩, ⟨148, true, (110913/1000000)⟩, ⟨138, true, (4017/20000)⟩, ⟨389, true, (25949/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 45, 71, 56, 25], ⟨149, true, (118917/1000000)⟩⟩, ⟨.polynomial 17, [78, 43, 11, 53, 16], ⟨127, true, (26937/250000)⟩⟩, ⟨.polynomial 18, [14, 1, 86, 76, 25], ⟨49, true, (162713/1000000)⟩⟩, ⟨.polynomial 19, [15, 44, 87, 71, 26], ⟨69, true, (26569/250000)⟩⟩, ⟨.polynomial 20, [81, 87, 9, 100, 79, 6, 28], ⟨46, true, (50001/500000)⟩⟩, ⟨.polynomial 21, [82, 87, 4, 100, 79, 90, 28], ⟨47, true, (178541/1000000)⟩⟩, ⟨.polynomial 22, [67, 88, 51, 95, 10, 91, 25], ⟨57, true, (30887/250000)⟩⟩, ⟨.polynomial 23, [60, 89, 49, 4, 59, 3, 37], ⟨467, true, (117587/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (117587/1000000)⟩, ⟨57, true, (30887/250000)⟩, ⟨47, true, (178541/1000000)⟩, ⟨46, true, (50001/500000)⟩, ⟨69, true, (26569/250000)⟩, ⟨49, true, (162713/1000000)⟩, ⟨127, true, (26937/250000)⟩, ⟨149, true, (118917/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 82, 49, 19, 66, 84, 34], ⟨369, true, (23381/250000)⟩⟩, ⟨.polynomial 25, [85, 67, 77, 73, 83, 69, 38], ⟨469, true, (28053/200000)⟩⟩, ⟨.polynomial 26, [79, 68, 76, 70, 78, 16, 39], ⟨689, true, (10693/100000)⟩⟩, ⟨.polynomial 27, [106, 10, 93, 88, 23, 63, 43], ⟨279, true, (57837/500000)⟩⟩, ⟨.polynomial 28, [79, 57, 78, 59, 0, 58, 37], ⟨789, true, (96527/1000000)⟩⟩, ⟨.polynomial 29, [90, 96, 16, 82, 110, 63, 51], ⟨168, true, (155883/1000000)⟩⟩, ⟨.polynomial 30, [112, 55, 17, 82, 111, 4, 40], ⟨69, true, (141427/1000000)⟩⟩, ⟨.polynomial 31, [113, 55, 92, 97, 112, 64, 47], ⟨279, true, (131659/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (131659/1000000)⟩, ⟨69, true, (141427/1000000)⟩, ⟨168, true, (155883/1000000)⟩, ⟨789, true, (96527/1000000)⟩, ⟨279, true, (57837/500000)⟩, ⟨689, true, (10693/100000)⟩, ⟨469, true, (28053/200000)⟩, ⟨369, true, (23381/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (131659/1000000)⟩, ⟨69, true, (141427/1000000)⟩, ⟨168, true, (155883/1000000)⟩, ⟨789, true, (96527/1000000)⟩, ⟨689, true, (10693/100000)⟩, ⟨469, true, (28053/200000)⟩, ⟨369, true, (23381/250000)⟩, ⟨467, true, (117587/1000000)⟩, ⟨57, true, (30887/250000)⟩, ⟨47, true, (178541/1000000)⟩, ⟨46, true, (50001/500000)⟩, ⟨127, true, (26937/250000)⟩, ⟨189, true, (31671/250000)⟩, ⟨359, true, (13497/125000)⟩, ⟨389, true, (25949/250000)⟩, ⟨346, true, (101499/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨126, true, (105997/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (2888062958419/5500000000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 16, 20, 23, 24, 25, 26, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 84, 85, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 106, 107, 108, 110, 112, 113, 115] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [77, 40, 56, 69, 76, 44, 32], ⟨379, true, (188587/1000000)⟩⟩, ⟨.polynomial 33, [67, 41, 53, 1, 66, 45, 27], ⟨479, true, (14471/125000)⟩⟩, ⟨.polynomial 34, [81, 12, 66], ⟨24, true, (143001/500000)⟩⟩, ⟨.polynomial 35, [78, 13, 18], ⟨34, true, (294501/1000000)⟩⟩, ⟨.polynomial 36, [79, 5, 10], ⟨39, true, (327951/1000000)⟩⟩, ⟨.polynomial 37, [14, 77, 54], ⟨14, true, (364541/1000000)⟩⟩, ⟨.polynomial 38, [14, 78, 53], ⟨15, true, (77387/250000)⟩⟩, ⟨.polynomial 39, [34, 71, 24], ⟨146, false, (338749/500000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (338749/500000)⟩, ⟨15, true, (77387/250000)⟩, ⟨14, true, (364541/1000000)⟩, ⟨39, true, (327951/1000000)⟩, ⟨34, true, (294501/1000000)⟩, ⟨24, true, (143001/500000)⟩, ⟨479, true, (14471/125000)⟩, ⟨379, true, (188587/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [35, 19, 57], ⟨247, false, (675747/1000000)⟩⟩, ⟨.polynomial 41, [73, 70, 14], ⟨249, true, (65253/200000)⟩⟩, ⟨.polynomial 42, [72, 71, 14], ⟨289, true, (29293/100000)⟩⟩, ⟨.polynomial 43, [65, 10, 51], ⟨139, true, (374587/1000000)⟩⟩, ⟨.polynomial 44, [61, 19, 54], ⟨146, true, (303587/1000000)⟩⟩, ⟨.polynomial 45, [84, 31], ⟨16, true, (16533/125000)⟩⟩, ⟨.polynomial 46, [55, 45], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 47, [92, 49], ⟨58, true, (119193/500000)⟩⟩]
def state5 : List Endpoint := [⟨58, true, (119193/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨16, true, (16533/125000)⟩, ⟨146, true, (303587/1000000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨289, true, (29293/100000)⟩, ⟨249, true, (65253/200000)⟩, ⟨247, false, (675747/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 47], ⟨49, true, (105049/500000)⟩⟩, ⟨.polynomial 49, [10], ⟨13, true, (77387/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [57, 82, 28, 97, 92, 85, 76], ⟨368, true, (59187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [57, 81, 89, 98, 2, 9, 67], ⟨469, true, (38763/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [55, 75, 6, 95, 15, 8], ⟨369, true, (19799/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 76, 7, 96, 5, 37, 67], ⟨568, true, (35257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 77, 8, 97, 95, 35, 67], ⟨569, true, (96001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [57, 4, 93, 98, 100, 7], ⟨56, true, (63483/500000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (63483/500000)⟩, ⟨569, true, (96001/1000000)⟩, ⟨568, true, (35257/250000)⟩, ⟨369, true, (19799/200000)⟩, ⟨469, true, (38763/250000)⟩, ⟨368, true, (59187/500000)⟩, ⟨13, true, (77387/250000)⟩, ⟨49, true, (105049/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 5, 94, 99, 17, 80, 70], ⟨156, true, (306321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [59, 6, 95, 100, 94, 24, 28], ⟨679, true, (13673/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [58, 73, 98, 34, 96, 4, 28], ⟨678, true, (111539/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [58, 67, 96, 99, 106, 44, 88], ⟨267, true, (23947/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [59, 68, 97, 100, 24, 87, 85], ⟨347, true, (139727/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [60, 69, 98, 101, 106, 85, 42], ⟨357, true, (5779/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [61, 70, 99, 102, 40, 17, 10], ⟨467, true, (155499/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [62, 71, 100, 103, 7, 6, 8], ⟨567, true, (5911/40000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (5911/40000)⟩, ⟨467, true, (155499/1000000)⟩, ⟨357, true, (5779/20000)⟩, ⟨347, true, (139727/500000)⟩, ⟨267, true, (23947/250000)⟩, ⟨678, true, (111539/1000000)⟩, ⟨679, true, (13673/125000)⟩, ⟨156, true, (306321/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨567, true, (5911/40000)⟩, ⟨467, true, (155499/1000000)⟩, ⟨357, true, (5779/20000)⟩, ⟨347, true, (139727/500000)⟩, ⟨267, true, (23947/250000)⟩, ⟨678, true, (111539/1000000)⟩, ⟨679, true, (13673/125000)⟩, ⟨369, true, (19799/200000)⟩, ⟨368, true, (59187/500000)⟩, ⟨13, true, (77387/250000)⟩, ⟨58, true, (119193/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨146, true, (303587/1000000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨289, true, (29293/100000)⟩, ⟨249, true, (65253/200000)⟩, ⟨247, false, (675747/1000000)⟩, ⟨146, false, (338749/500000)⟩, ⟨15, true, (77387/250000)⟩, ⟨24, true, (143001/500000)⟩, ⟨479, true, (14471/125000)⟩, ⟨279, true, (131659/1000000)⟩, ⟨168, true, (155883/1000000)⟩, ⟨127, true, (26937/250000)⟩, ⟨189, true, (31671/250000)⟩, ⟨359, true, (13497/125000)⟩, ⟨389, true, (25949/250000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 11, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 34, 43, 44, 45, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 109, 110, 111, 112, 113] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [40, 47, 72, 75, 10, 51, 49], ⟨578, true, (157047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [40, 60, 28, 72, 15, 27, 25], ⟨689, true, (16709/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [40, 59, 6, 73, 17, 63, 22], ⟨469, true, (164967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [40, 10, 67, 74, 83, 12, 77], ⟨16, true, (142717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [40, 16, 31, 71, 37, 32], ⟨169, false, (3149/6250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [21, 6, 9, 72, 73, 28], ⟨126, true, (28301/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 59, 64, 9, 31, 60, 56], ⟨579, true, (94589/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [24, 55, 8, 60, 75, 1], ⟨127, true, (27701/250000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (27701/250000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨126, true, (28301/250000)⟩, ⟨169, false, (3149/6250)⟩, ⟨16, true, (142717/1000000)⟩, ⟨469, true, (164967/1000000)⟩, ⟨689, true, (16709/125000)⟩, ⟨578, true, (157047/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [85, 51], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 51, [13, 57], ⟨124, true, (347819/500000)⟩⟩, ⟨.polynomial 52, [86, 6, 69], ⟨13, true, (328717/1000000)⟩⟩, ⟨.polynomial 53, [87, 84, 19], ⟨38, true, (152187/500000)⟩⟩, ⟨.polynomial 54, [88, 23, 19], ⟨39, true, (352793/1000000)⟩⟩, ⟨.polynomial 55, [84, 7, 72], ⟨123, true, (74801/250000)⟩⟩, ⟨.polynomial 0, [50, 81, 8], ⟨146, false, (670291/1000000)⟩⟩, ⟨.polynomial 1, [51, 7, 68], ⟨247, false, (672691/1000000)⟩⟩]
def state9 : List Endpoint := [⟨247, false, (672691/1000000)⟩, ⟨146, false, (670291/1000000)⟩, ⟨123, true, (74801/250000)⟩, ⟨39, true, (352793/1000000)⟩, ⟨38, true, (152187/500000)⟩, ⟨13, true, (328717/1000000)⟩, ⟨124, true, (347819/500000)⟩, ⟨58, true, (245491/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [83, 80, 13], ⟨249, true, (350967/1000000)⟩⟩, ⟨.polynomial 57, [11, 82, 39], ⟨128, true, (362087/1000000)⟩⟩, ⟨.polynomial 58, [10, 39, 65], ⟨129, true, (335463/1000000)⟩⟩, ⟨.polynomial 59, [23, 84, 24], ⟨278, true, (300327/1000000)⟩⟩, ⟨.polynomial 60, [85, 84, 18], ⟨289, true, (39959/125000)⟩⟩, ⟨.polynomial 61, [24, 79, 74], ⟨134, true, (232727/500000)⟩⟩, ⟨.polynomial 62, [75, 23, 70], ⟨146, true, (341499/1000000)⟩⟩, ⟨.polynomial 63, [75, 23, 71], ⟨156, true, (13351/40000)⟩⟩]
def state10 : List Endpoint := [⟨156, true, (13351/40000)⟩, ⟨146, true, (341499/1000000)⟩, ⟨134, true, (232727/500000)⟩, ⟨289, true, (39959/125000)⟩, ⟨278, true, (300327/1000000)⟩, ⟨129, true, (335463/1000000)⟩, ⟨128, true, (362087/1000000)⟩, ⟨249, true, (350967/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 64, [72, 71, 30], ⟨169, true, (36923/125000)⟩⟩, ⟨.polynomial 65, [102, 98, 101, 16, 68], ⟨56, true, (128141/1000000)⟩⟩, ⟨.polynomial 4, [12, 92, 96, 16, 60], ⟨234, true, (110231/1000000)⟩⟩, ⟨.polynomial 5, [17, 31, 94, 19, 11], ⟨126, true, (57187/500000)⟩⟩, ⟨.polynomial 6, [105, 90, 16, 91, 73], ⟨358, true, (6569/62500)⟩⟩, ⟨.polynomial 8, [17, 90, 16, 91, 74], ⟨389, true, (23737/200000)⟩⟩, ⟨.polynomial 10, [8, 85, 92, 86, 62], ⟨148, true, (116457/1000000)⟩⟩, ⟨.polynomial 66, [108, 81, 49, 56, 61], ⟨59, true, (94333/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (94333/1000000)⟩, ⟨148, true, (116457/1000000)⟩, ⟨389, true, (23737/200000)⟩, ⟨358, true, (6569/62500)⟩, ⟨126, true, (57187/500000)⟩, ⟨234, true, (110231/1000000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨169, true, (36923/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨59, true, (94333/1000000)⟩, ⟨148, true, (116457/1000000)⟩, ⟨389, true, (23737/200000)⟩, ⟨358, true, (6569/62500)⟩, ⟨126, true, (57187/500000)⟩, ⟨234, true, (110231/1000000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨169, true, (36923/125000)⟩, ⟨156, true, (13351/40000)⟩, ⟨146, true, (341499/1000000)⟩, ⟨134, true, (232727/500000)⟩, ⟨289, true, (39959/125000)⟩, ⟨278, true, (300327/1000000)⟩, ⟨129, true, (335463/1000000)⟩, ⟨128, true, (362087/1000000)⟩, ⟨249, true, (350967/1000000)⟩, ⟨146, false, (670291/1000000)⟩, ⟨38, true, (152187/500000)⟩, ⟨13, true, (328717/1000000)⟩, ⟨124, true, (347819/500000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨169, false, (3149/6250)⟩, ⟨16, true, (142717/1000000)⟩, ⟨578, true, (157047/1000000)⟩, ⟨357, true, (5779/20000)⟩, ⟨368, true, (59187/500000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨24, true, (143001/500000)⟩, ⟨479, true, (14471/125000)⟩, ⟨279, true, (131659/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 25, 27, 28, 31, 34, 40, 45, 51, 52, 53, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [19, 50, 13, 56, 36], ⟨149, true, (31869/250000)⟩⟩, ⟨.polynomial 17, [20, 49, 5, 54, 17], ⟨127, true, (22477/200000)⟩⟩, ⟨.polynomial 67, [16, 52, 15, 53, 38], ⟨189, true, (139611/1000000)⟩⟩, ⟨.polynomial 68, [18, 53, 16, 57, 34], ⟨259, true, (60121/500000)⟩⟩, ⟨.polynomial 20, [23, 76, 5, 82, 70, 27, 39], ⟨46, true, (21159/200000)⟩⟩, ⟨.polynomial 24, [64, 20, 12, 10, 32, 72, 42], ⟨369, true, (114133/1000000)⟩⟩, ⟨.polynomial 69, [27, 24, 77, 66, 6, 64, 38], ⟨57, true, (129167/1000000)⟩⟩, ⟨.polynomial 25, [74, 34, 71, 17, 22, 66, 46], ⟨469, true, (83913/500000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (83913/500000)⟩, ⟨57, true, (129167/1000000)⟩, ⟨369, true, (114133/1000000)⟩, ⟨46, true, (21159/200000)⟩, ⟨259, true, (60121/500000)⟩, ⟨189, true, (139611/1000000)⟩, ⟨127, true, (22477/200000)⟩, ⟨149, true, (31869/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [27, 34, 9, 78, 74, 67, 43], ⟨346, true, (121317/1000000)⟩⟩, ⟨.polynomial 28, [21, 59, 20, 61, 39, 60, 45], ⟨789, true, (54089/500000)⟩⟩, ⟨.polynomial 71, [13, 33, 30, 69, 27, 18, 54], ⟨168, true, (159069/1000000)⟩⟩, ⟨.polynomial 31, [39, 58, 30, 82, 90, 40, 53], ⟨279, true, (67769/500000)⟩⟩, ⟨.polynomial 32, [88, 59, 72, 83, 30, 33, 53], ⟨379, true, (6137/31250)⟩⟩, ⟨.polynomial 33, [81, 60, 69, 1, 32, 34, 49], ⟨479, true, (58927/500000)⟩⟩, ⟨.polynomial 34, [92, 9, 81], ⟨24, true, (58359/200000)⟩⟩, ⟨.polynomial 35, [90, 10, 6], ⟨34, true, (20007/62500)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (20007/62500)⟩, ⟨24, true, (58359/200000)⟩, ⟨479, true, (58927/500000)⟩, ⟨379, true, (6137/31250)⟩, ⟨279, true, (67769/500000)⟩, ⟨168, true, (159069/1000000)⟩, ⟨789, true, (54089/500000)⟩, ⟨346, true, (121317/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [53, 83, 20], ⟨146, false, (669121/1000000)⟩⟩, ⟨.polynomial 40, [54, 15, 70], ⟨247, false, (67111/100000)⟩⟩, ⟨.polynomial 41, [85, 82, 10], ⟨249, true, (176913/500000)⟩⟩, ⟨.polynomial 72, [23, 84, 8], ⟨128, true, (366443/1000000)⟩⟩, ⟨.polynomial 43, [78, 7, 67], ⟨139, true, (23899/62500)⟩⟩, ⟨.polynomial 46, [28, 61], ⟨69, true, (170241/1000000)⟩⟩, ⟨.polynomial 73, [31, 44], ⟨469, true, (86653/500000)⟩⟩, ⟨.polynomial 74, [33], ⟨145, false, (267273/500000)⟩⟩]
def state14 : List Endpoint := [⟨145, false, (267273/500000)⟩, ⟨469, true, (86653/500000)⟩, ⟨69, true, (170241/1000000)⟩, ⟨139, true, (23899/62500)⟩, ⟨128, true, (366443/1000000)⟩, ⟨249, true, (176913/500000)⟩, ⟨247, false, (67111/100000)⟩, ⟨146, false, (669121/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 91, 19, 102, 41, 93, 86], ⟨368, true, (30459/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [68, 0, 97, 100, 18, 50, 49], ⟨567, true, (160189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [69, 1, 98, 101, 97, 13, 16], ⟨679, true, (112599/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [67, 74, 98, 101, 12, 46, 8], ⟨247, true, (391761/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [68, 75, 99, 102, 106, 32, 92], ⟨267, true, (48793/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [69, 76, 100, 103, 106, 9, 40], ⟨278, true, (30649/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [70, 77, 101, 104, 14, 40, 91], ⟨347, true, (58193/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [71, 78, 102, 105, 26, 40, 8], ⟨467, true, (85429/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (85429/500000)⟩, ⟨347, true, (58193/200000)⟩, ⟨278, true, (30649/100000)⟩, ⟨267, true, (48793/500000)⟩, ⟨247, true, (391761/1000000)⟩, ⟨679, true, (112599/1000000)⟩, ⟨567, true, (160189/1000000)⟩, ⟨368, true, (30459/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [72, 79, 103, 106, 52, 83, 81], ⟨578, true, (158571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 92, 37, 103, 14, 94, 32], ⟨469, true, (87219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 93, 38, 104, 45, 36, 31], ⟨689, true, (29991/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [73, 29, 99, 105, 114, 53, 108], ⟨16, true, (29017/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 45, 40, 103, 70, 67], ⟨169, false, (251739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [74, 90, 35, 9, 33, 91, 87], ⟨579, true, (9589/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [20, 6, 9, 105, 57, 36], ⟨126, true, (58363/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [22, 87, 7, 92, 58, 0], ⟨127, true, (112909/1000000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (112909/1000000)⟩, ⟨126, true, (58363/500000)⟩, ⟨579, true, (9589/100000)⟩, ⟨169, false, (251739/500000)⟩, ⟨16, true, (29017/200000)⟩, ⟨689, true, (29991/200000)⟩, ⟨469, true, (87219/500000)⟩, ⟨578, true, (158571/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨127, true, (112909/1000000)⟩, ⟨126, true, (58363/500000)⟩, ⟨579, true, (9589/100000)⟩, ⟨169, false, (251739/500000)⟩, ⟨16, true, (29017/200000)⟩, ⟨689, true, (29991/200000)⟩, ⟨469, true, (87219/500000)⟩, ⟨578, true, (158571/1000000)⟩, ⟨467, true, (85429/500000)⟩, ⟨347, true, (58193/200000)⟩, ⟨278, true, (30649/100000)⟩, ⟨267, true, (48793/500000)⟩, ⟨679, true, (112599/1000000)⟩, ⟨567, true, (160189/1000000)⟩, ⟨368, true, (30459/250000)⟩, ⟨145, false, (267273/500000)⟩, ⟨69, true, (170241/1000000)⟩, ⟨139, true, (23899/62500)⟩, ⟨24, true, (58359/200000)⟩, ⟨479, true, (58927/500000)⟩, ⟨279, true, (67769/500000)⟩, ⟨168, true, (159069/1000000)⟩, ⟨369, true, (114133/1000000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨357, true, (5779/20000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 25, 26, 28, 29, 34, 46, 60, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [11, 43], ⟨124, true, (174359/250000)⟩⟩, ⟨.polynomial 52, [70, 5, 54], ⟨13, true, (66217/200000)⟩⟩, ⟨.polynomial 53, [71, 68, 16], ⟨38, true, (76959/250000)⟩⟩, ⟨.polynomial 54, [72, 19, 25], ⟨39, true, (188687/500000)⟩⟩, ⟨.polynomial 55, [68, 5, 57], ⟨123, true, (151363/500000)⟩⟩, ⟨.polynomial 0, [37, 66, 6], ⟨146, false, (666769/1000000)⟩⟩, ⟨.polynomial 1, [38, 6, 53], ⟨247, false, (335293/500000)⟩⟩, ⟨.polynomial 56, [68, 65, 13], ⟨249, true, (180219/500000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (180219/500000)⟩, ⟨247, false, (335293/500000)⟩, ⟨146, false, (666769/1000000)⟩, ⟨123, true, (151363/500000)⟩, ⟨39, true, (188687/500000)⟩, ⟨38, true, (76959/250000)⟩, ⟨13, true, (66217/200000)⟩, ⟨124, true, (174359/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [9, 67, 29], ⟨128, true, (73759/200000)⟩⟩, ⟨.polynomial 58, [9, 29, 51], ⟨129, true, (341447/1000000)⟩⟩, ⟨.polynomial 60, [69, 68, 15], ⟨289, true, (67191/200000)⟩⟩, ⟨.polynomial 61, [20, 63, 58], ⟨134, true, (95393/200000)⟩⟩, ⟨.polynomial 62, [59, 20, 55], ⟨146, true, (178429/500000)⟩⟩, ⟨.polynomial 63, [59, 26, 56], ⟨156, true, (346189/1000000)⟩⟩, ⟨.polynomial 64, [57, 56, 26], ⟨169, true, (298599/1000000)⟩⟩, ⟨.polynomial 4, [10, 75, 78, 14, 45], ⟨234, true, (5541/50000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (5541/50000)⟩, ⟨169, true, (298599/1000000)⟩, ⟨156, true, (346189/1000000)⟩, ⟨146, true, (178429/500000)⟩, ⟨134, true, (95393/200000)⟩, ⟨289, true, (67191/200000)⟩, ⟨129, true, (341447/1000000)⟩, ⟨128, true, (73759/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [15, 27, 77, 16, 9], ⟨126, true, (3661/31250)⟩⟩, ⟨.polynomial 6, [87, 73, 14, 74, 57], ⟨358, true, (52811/500000)⟩⟩, ⟨.polynomial 8, [15, 73, 14, 74, 58], ⟨389, true, (2447/20000)⟩⟩, ⟨.polynomial 10, [7, 68, 75, 69, 47], ⟨148, true, (118733/1000000)⟩⟩, ⟨.polynomial 11, [77, 64, 74, 68, 35], ⟨359, true, (113639/1000000)⟩⟩, ⟨.polynomial 17, [20, 64, 4, 68, 15], ⟨127, true, (113617/1000000)⟩⟩, ⟨.polynomial 67, [13, 66, 12, 67, 53], ⟨189, true, (142129/1000000)⟩⟩, ⟨.polynomial 75, [19, 67, 90, 2, 50], ⟨59, true, (96813/1000000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (96813/1000000)⟩, ⟨189, true, (142129/1000000)⟩, ⟨127, true, (113617/1000000)⟩, ⟨359, true, (113639/1000000)⟩, ⟨148, true, (118733/1000000)⟩, ⟨389, true, (2447/20000)⟩, ⟨358, true, (52811/500000)⟩, ⟨126, true, (3661/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 68, [16, 68, 14, 72, 50], ⟨259, true, (122949/1000000)⟩⟩, ⟨.polynomial 20, [24, 91, 5, 97, 85, 29, 55], ⟨46, true, (106509/1000000)⟩⟩, ⟨.polynomial 24, [79, 18, 11, 10, 43, 87, 58], ⟨369, true, (11657/100000)⟩⟩, ⟨.polynomial 69, [29, 25, 92, 81, 3, 79, 54], ⟨57, true, (2609/20000)⟩⟩, ⟨.polynomial 70, [27, 42, 8, 92, 88, 81, 58], ⟨346, true, (124699/1000000)⟩⟩, ⟨.polynomial 28, [39, 73, 18, 75, 49, 74, 60], ⟨789, true, (13979/125000)⟩⟩, ⟨.polynomial 71, [12, 34, 54, 83, 27, 16, 69], ⟨168, true, (165117/1000000)⟩⟩, ⟨.polynomial 31, [49, 73, 30, 96, 104, 50, 68], ⟨279, true, (136733/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (136733/1000000)⟩, ⟨168, true, (165117/1000000)⟩, ⟨789, true, (13979/125000)⟩, ⟨346, true, (124699/1000000)⟩, ⟨57, true, (2609/20000)⟩, ⟨369, true, (11657/100000)⟩, ⟨46, true, (106509/1000000)⟩, ⟨259, true, (122949/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [102, 74, 86, 97, 30, 34, 68], ⟨379, true, (3084/15625)⟩⟩, ⟨.polynomial 33, [95, 75, 83, 1, 32, 35, 64], ⟨479, true, (59663/500000)⟩⟩, ⟨.polynomial 34, [106, 8, 95], ⟨24, true, (292509/1000000)⟩⟩, ⟨.polynomial 35, [104, 9, 6], ⟨34, true, (20263/62500)⟩⟩, ⟨.polynomial 39, [68, 97, 19], ⟨146, false, (666343/1000000)⟩⟩, ⟨.polynomial 40, [69, 15, 84], ⟨247, false, (334939/500000)⟩⟩, ⟨.polynomial 72, [21, 97, 7], ⟨128, true, (375269/1000000)⟩⟩, ⟨.polynomial 43, [91, 6, 81], ⟨139, true, (23961/62500)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (23961/62500)⟩, ⟨128, true, (375269/1000000)⟩, ⟨247, false, (334939/500000)⟩, ⟨146, false, (666343/1000000)⟩, ⟨34, true, (20263/62500)⟩, ⟨24, true, (292509/1000000)⟩, ⟨479, true, (59663/500000)⟩, ⟨379, true, (3084/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨139, true, (23961/62500)⟩, ⟨128, true, (375269/1000000)⟩, ⟨247, false, (334939/500000)⟩, ⟨146, false, (666343/1000000)⟩, ⟨34, true, (20263/62500)⟩, ⟨24, true, (292509/1000000)⟩, ⟨479, true, (59663/500000)⟩, ⟨379, true, (3084/15625)⟩, ⟨279, true, (136733/1000000)⟩, ⟨168, true, (165117/1000000)⟩, ⟨789, true, (13979/125000)⟩, ⟨57, true, (2609/20000)⟩, ⟨369, true, (11657/100000)⟩, ⟨46, true, (106509/1000000)⟩, ⟨259, true, (122949/1000000)⟩, ⟨189, true, (142129/1000000)⟩, ⟨127, true, (113617/1000000)⟩, ⟨359, true, (113639/1000000)⟩, ⟨389, true, (2447/20000)⟩, ⟨126, true, (3661/31250)⟩, ⟨169, true, (298599/1000000)⟩, ⟨146, true, (178429/500000)⟩, ⟨134, true, (95393/200000)⟩, ⟨289, true, (67191/200000)⟩, ⟨249, true, (180219/500000)⟩, ⟨38, true, (76959/250000)⟩, ⟨13, true, (66217/200000)⟩, ⟨124, true, (174359/250000)⟩, ⟨169, false, (251739/500000)⟩, ⟨578, true, (158571/1000000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨357, true, (5779/20000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 23, 25, 27, 28, 29, 32, 37, 38, 39, 43, 47, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [20, 42], ⟨69, true, (172093/1000000)⟩⟩, ⟨.polynomial 73, [22, 29], ⟨469, true, (181227/1000000)⟩⟩, ⟨.polynomial 74, [24], ⟨145, false, (104607/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 71, 16, 82, 28, 73, 66], ⟨368, true, (30577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [49, 0, 77, 80, 15, 36, 33], ⟨567, true, (1613/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [50, 1, 78, 81, 77, 12, 15], ⟨679, true, (113367/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [48, 55, 78, 81, 11, 33, 30], ⟨247, true, (196987/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [49, 56, 79, 82, 86, 26, 72], ⟨267, true, (49091/500000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (49091/500000)⟩, ⟨247, true, (196987/500000)⟩, ⟨679, true, (113367/1000000)⟩, ⟨567, true, (1613/10000)⟩, ⟨368, true, (30577/250000)⟩, ⟨145, false, (104607/200000)⟩, ⟨469, true, (181227/1000000)⟩, ⟨69, true, (172093/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [50, 57, 80, 83, 86, 9, 31], ⟨278, true, (155939/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [51, 58, 81, 84, 13, 31, 71], ⟨347, true, (147157/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [52, 59, 82, 85, 87, 71, 27], ⟨357, true, (146091/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [53, 60, 83, 86, 24, 32, 9], ⟨467, true, (176261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [53, 72, 31, 83, 35, 30, 27], ⟨689, true, (38809/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 25, 78, 84, 93, 39, 87], ⟨16, true, (145377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [53, 35, 33, 82, 50, 47], ⟨169, false, (251679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 69, 31, 8, 29, 70, 66], ⟨579, true, (96177/1000000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (96177/1000000)⟩, ⟨169, false, (251679/500000)⟩, ⟨16, true, (145377/1000000)⟩, ⟨689, true, (38809/250000)⟩, ⟨467, true, (176261/1000000)⟩, ⟨357, true, (146091/500000)⟩, ⟨347, true, (147157/500000)⟩, ⟨278, true, (155939/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [18, 4, 8, 84, 43, 32], ⟨126, true, (58997/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [20, 67, 5, 71, 44, 0], ⟨127, true, (113807/1000000)⟩⟩, ⟨.polynomial 51, [10, 68], ⟨124, true, (43627/62500)⟩⟩, ⟨.polynomial 52, [95, 5, 79], ⟨13, true, (331377/1000000)⟩⟩, ⟨.polynomial 53, [96, 93, 16], ⟨38, true, (77077/250000)⟩⟩, ⟨.polynomial 54, [97, 20, 33], ⟨39, true, (381663/1000000)⟩⟩, ⟨.polynomial 55, [93, 5, 82], ⟨123, true, (151997/500000)⟩⟩, ⟨.polynomial 0, [62, 91, 6], ⟨146, false, (665501/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (665501/1000000)⟩, ⟨123, true, (151997/500000)⟩, ⟨39, true, (381663/1000000)⟩, ⟨38, true, (77077/250000)⟩, ⟨13, true, (331377/1000000)⟩, ⟨124, true, (43627/62500)⟩, ⟨127, true, (113807/1000000)⟩, ⟨126, true, (58997/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [63, 6, 78], ⟨247, false, (83711/125000)⟩⟩, ⟨.polynomial 56, [93, 90, 23], ⟨249, true, (367227/1000000)⟩⟩, ⟨.polynomial 57, [9, 92, 35], ⟨128, true, (376111/1000000)⟩⟩, ⟨.polynomial 58, [9, 35, 76], ⟨129, true, (17177/50000)⟩⟩, ⟨.polynomial 60, [94, 93, 15], ⟨289, true, (85309/250000)⟩⟩, ⟨.polynomial 61, [19, 88, 83], ⟨134, true, (240157/500000)⟩⟩, ⟨.polynomial 62, [84, 18, 80], ⟨146, true, (362261/1000000)⟩⟩, ⟨.polynomial 63, [84, 26, 81], ⟨156, true, (3473/10000)⟩⟩]
def state25 : List Endpoint := [⟨156, true, (3473/10000)⟩, ⟨146, true, (362261/1000000)⟩, ⟨134, true, (240157/500000)⟩, ⟨289, true, (85309/250000)⟩, ⟨129, true, (17177/50000)⟩, ⟨128, true, (376111/1000000)⟩, ⟨249, true, (367227/1000000)⟩, ⟨247, false, (83711/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨156, true, (3473/10000)⟩, ⟨146, true, (362261/1000000)⟩, ⟨134, true, (240157/500000)⟩, ⟨289, true, (85309/250000)⟩, ⟨129, true, (17177/50000)⟩, ⟨128, true, (376111/1000000)⟩, ⟨249, true, (367227/1000000)⟩, ⟨247, false, (83711/125000)⟩, ⟨146, false, (665501/1000000)⟩, ⟨123, true, (151997/500000)⟩, ⟨39, true, (381663/1000000)⟩, ⟨38, true, (77077/250000)⟩, ⟨13, true, (331377/1000000)⟩, ⟨124, true, (43627/62500)⟩, ⟨127, true, (113807/1000000)⟩, ⟨579, true, (96177/1000000)⟩, ⟨169, false, (251679/500000)⟩, ⟨16, true, (145377/1000000)⟩, ⟨357, true, (146091/500000)⟩, ⟨278, true, (155939/500000)⟩, ⟨267, true, (49091/500000)⟩, ⟨679, true, (113367/1000000)⟩, ⟨368, true, (30577/250000)⟩, ⟨145, false, (104607/200000)⟩, ⟨139, true, (23961/62500)⟩, ⟨24, true, (292509/1000000)⟩, ⟨479, true, (59663/500000)⟩, ⟨279, true, (136733/1000000)⟩, ⟨578, true, (158571/1000000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23, 24, 26, 28, 29, 32, 37, 38, 40, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [48, 47, 21], ⟨169, true, (299367/1000000)⟩⟩, ⟨.polynomial 4, [10, 66, 69, 14, 36], ⟨234, true, (111027/1000000)⟩⟩, ⟨.polynomial 5, [15, 22, 68, 16, 9], ⟨126, true, (118141/1000000)⟩⟩, ⟨.polynomial 6, [78, 64, 14, 65, 48], ⟨358, true, (26423/250000)⟩⟩, ⟨.polynomial 8, [15, 64, 14, 65, 49], ⟨389, true, (24591/200000)⟩⟩, ⟨.polynomial 10, [7, 59, 66, 60, 38], ⟨148, true, (23879/200000)⟩⟩, ⟨.polynomial 11, [68, 55, 65, 59, 29], ⟨359, true, (5807/50000)⟩⟩, ⟨.polynomial 17, [20, 55, 4, 59, 15], ⟨127, true, (22811/200000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (22811/200000)⟩, ⟨359, true, (5807/50000)⟩, ⟨148, true, (23879/200000)⟩, ⟨389, true, (24591/200000)⟩, ⟨358, true, (26423/250000)⟩, ⟨126, true, (118141/1000000)⟩, ⟨234, true, (111027/1000000)⟩, ⟨169, true, (299367/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [13, 57, 12, 58, 44], ⟨189, true, (28713/200000)⟩⟩, ⟨.polynomial 75, [19, 58, 81, 2, 41], ⟨59, true, (49201/500000)⟩⟩, ⟨.polynomial 68, [16, 59, 14, 63, 41], ⟨259, true, (24901/200000)⟩⟩, ⟨.polynomial 20, [24, 82, 5, 88, 76, 28, 46], ⟨46, true, (106681/1000000)⟩⟩, ⟨.polynomial 24, [70, 18, 11, 10, 36, 78, 49], ⟨369, true, (117563/1000000)⟩⟩, ⟨.polynomial 69, [28, 25, 83, 72, 3, 70, 45], ⟨57, true, (65421/500000)⟩⟩, ⟨.polynomial 70, [27, 36, 8, 83, 79, 72, 49], ⟨346, true, (125251/1000000)⟩⟩, ⟨.polynomial 28, [34, 64, 18, 66, 42, 65, 51], ⟨789, true, (113377/1000000)⟩⟩]
def state27 : List Endpoint := [⟨789, true, (113377/1000000)⟩, ⟨346, true, (125251/1000000)⟩, ⟨57, true, (65421/500000)⟩, ⟨369, true, (117563/1000000)⟩, ⟨46, true, (106681/1000000)⟩, ⟨259, true, (24901/200000)⟩, ⟨59, true, (49201/500000)⟩, ⟨189, true, (28713/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 71, [12, 33, 46, 74, 27, 16, 60], ⟨168, true, (165741/1000000)⟩⟩, ⟨.polynomial 31, [42, 64, 30, 87, 95, 43, 59], ⟨279, true, (137077/1000000)⟩⟩, ⟨.polynomial 32, [93, 65, 77, 88, 30, 33, 59], ⟨379, true, (197563/1000000)⟩⟩, ⟨.polynomial 33, [86, 66, 74, 1, 32, 34, 55], ⟨479, true, (59843/500000)⟩⟩, ⟨.polynomial 34, [97, 8, 86], ⟨24, true, (292681/1000000)⟩⟩, ⟨.polynomial 35, [95, 9, 6], ⟨34, true, (81233/250000)⟩⟩, ⟨.polynomial 39, [59, 88, 19], ⟨146, false, (332677/500000)⟩⟩, ⟨.polynomial 40, [60, 15, 75], ⟨247, false, (2092/3125)⟩⟩]
def state28 : List Endpoint := [⟨247, false, (2092/3125)⟩, ⟨146, false, (332677/500000)⟩, ⟨34, true, (81233/250000)⟩, ⟨24, true, (292681/1000000)⟩, ⟨479, true, (59843/500000)⟩, ⟨379, true, (197563/1000000)⟩, ⟨279, true, (137077/1000000)⟩, ⟨168, true, (165741/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 72, [21, 88, 7], ⟨128, true, (188441/500000)⟩⟩, ⟨.polynomial 43, [82, 6, 72], ⟨139, true, (383563/1000000)⟩⟩, ⟨.polynomial 46, [25, 66], ⟨69, true, (21567/125000)⟩⟩, ⟨.polynomial 73, [28, 43], ⟨469, true, (184013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [74, 94, 16, 105, 39, 96, 89], ⟨368, true, (122373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [72, 0, 100, 103, 15, 47, 57], ⟨567, true, (10131/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [73, 1, 101, 104, 100, 11, 14], ⟨679, true, (113653/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [71, 78, 101, 104, 10, 44, 37], ⟨247, true, (49457/125000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (49457/125000)⟩, ⟨679, true, (113653/1000000)⟩, ⟨567, true, (10131/62500)⟩, ⟨368, true, (122373/1000000)⟩, ⟨469, true, (184013/1000000)⟩, ⟨69, true, (21567/125000)⟩, ⟨139, true, (383563/1000000)⟩, ⟨128, true, (188441/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨247, true, (49457/125000)⟩, ⟨679, true, (113653/1000000)⟩, ⟨567, true, (10131/62500)⟩, ⟨368, true, (122373/1000000)⟩, ⟨469, true, (184013/1000000)⟩, ⟨69, true, (21567/125000)⟩, ⟨139, true, (383563/1000000)⟩, ⟨128, true, (188441/500000)⟩, ⟨247, false, (2092/3125)⟩, ⟨146, false, (332677/500000)⟩, ⟨34, true, (81233/250000)⟩, ⟨24, true, (292681/1000000)⟩, ⟨479, true, (59843/500000)⟩, ⟨279, true, (137077/1000000)⟩, ⟨168, true, (165741/1000000)⟩, ⟨369, true, (117563/1000000)⟩, ⟨46, true, (106681/1000000)⟩, ⟨259, true, (24901/200000)⟩, ⟨189, true, (28713/200000)⟩, ⟨127, true, (22811/200000)⟩, ⟨389, true, (24591/200000)⟩, ⟨126, true, (118141/1000000)⟩, ⟨146, true, (362261/1000000)⟩, ⟨134, true, (240157/500000)⟩, ⟨289, true, (85309/250000)⟩, ⟨13, true, (331377/1000000)⟩, ⟨124, true, (43627/62500)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 23, 24, 27, 29, 33, 34, 35, 44, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [38, 45, 68, 71, 75, 21, 61], ⟨267, true, (49197/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [39, 46, 69, 72, 75, 8, 25], ⟨278, true, (156679/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [40, 47, 70, 73, 12, 25, 60], ⟨347, true, (73797/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [41, 48, 71, 74, 19, 25, 7], ⟨467, true, (178117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [41, 60, 25, 71, 28, 24, 22], ⟨689, true, (156617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 20, 66, 72, 81, 30, 75], ⟨16, true, (145413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 28, 27, 70, 23, 57, 53], ⟨569, true, (106021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [42, 29, 28, 71, 39, 36], ⟨169, false, (125829/250000)⟩⟩]
def state30 : List Endpoint := [⟨169, false, (125829/250000)⟩, ⟨569, true, (106021/1000000)⟩, ⟨16, true, (145413/1000000)⟩, ⟨689, true, (156617/1000000)⟩, ⟨467, true, (178117/1000000)⟩, ⟨347, true, (73797/250000)⟩, ⟨278, true, (156679/500000)⟩, ⟨267, true, (49197/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 58, 27, 8, 25, 59, 55], ⟨579, true, (48171/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [17, 5, 8, 73, 35, 28], ⟨126, true, (118441/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [19, 56, 6, 60, 36, 0], ⟨127, true, (57061/500000)⟩⟩, ⟨.polynomial 51, [10, 57], ⟨124, true, (174561/250000)⟩⟩, ⟨.polynomial 52, [84, 6, 68], ⟨13, true, (331413/1000000)⟩⟩, ⟨.polynomial 53, [85, 82, 16], ⟨38, true, (308373/1000000)⟩⟩, ⟨.polynomial 54, [86, 19, 29], ⟨39, true, (383099/1000000)⟩⟩, ⟨.polynomial 55, [82, 5, 71], ⟨123, true, (304441/1000000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (304441/1000000)⟩, ⟨39, true, (383099/1000000)⟩, ⟨38, true, (308373/1000000)⟩, ⟨13, true, (331413/1000000)⟩, ⟨124, true, (174561/250000)⟩, ⟨127, true, (57061/500000)⟩, ⟨126, true, (118441/1000000)⟩, ⟨579, true, (48171/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [51, 80, 6], ⟨146, false, (332527/500000)⟩⟩, ⟨.polynomial 1, [52, 6, 67], ⟨247, false, (669373/1000000)⟩⟩, ⟨.polynomial 56, [82, 79, 22], ⟨249, true, (370013/1000000)⟩⟩, ⟨.polynomial 57, [9, 81, 33], ⟨128, true, (188591/500000)⟩⟩, ⟨.polynomial 58, [9, 33, 65], ⟨129, true, (344199/1000000)⟩⟩, ⟨.polynomial 60, [83, 82, 16], ⟨289, true, (342617/1000000)⟩⟩, ⟨.polynomial 61, [19, 77, 72], ⟨134, true, (120297/250000)⟩⟩, ⟨.polynomial 62, [73, 19, 69], ⟨146, true, (364117/1000000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (364117/1000000)⟩, ⟨134, true, (120297/250000)⟩, ⟨289, true, (342617/1000000)⟩, ⟨129, true, (344199/1000000)⟩, ⟨128, true, (188591/500000)⟩, ⟨249, true, (370013/1000000)⟩, ⟨247, false, (669373/1000000)⟩, ⟨146, false, (332527/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [73, 26, 70], ⟨156, true, (5439/15625)⟩⟩, ⟨.polynomial 64, [71, 70, 26], ⟨169, true, (299653/1000000)⟩⟩, ⟨.polynomial 4, [10, 89, 92, 14, 59], ⟨234, true, (1111/10000)⟩⟩, ⟨.polynomial 5, [15, 26, 91, 16, 9], ⟨126, true, (118493/1000000)⟩⟩, ⟨.polynomial 6, [101, 87, 14, 88, 71], ⟨358, true, (52851/500000)⟩⟩, ⟨.polynomial 8, [15, 87, 14, 88, 72], ⟨389, true, (61567/500000)⟩⟩, ⟨.polynomial 10, [7, 82, 89, 83, 61], ⟨148, true, (7473/62500)⟩⟩, ⟨.polynomial 17, [19, 77, 3, 81, 14], ⟨127, true, (114211/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (114211/1000000)⟩, ⟨148, true, (7473/62500)⟩, ⟨389, true, (61567/500000)⟩, ⟨358, true, (52851/500000)⟩, ⟨126, true, (118493/1000000)⟩, ⟨234, true, (1111/10000)⟩, ⟨169, true, (299653/1000000)⟩, ⟨156, true, (5439/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨127, true, (114211/1000000)⟩, ⟨148, true, (7473/62500)⟩, ⟨389, true, (61567/500000)⟩, ⟨358, true, (52851/500000)⟩, ⟨126, true, (118493/1000000)⟩, ⟨234, true, (1111/10000)⟩, ⟨169, true, (299653/1000000)⟩, ⟨156, true, (5439/15625)⟩, ⟨146, true, (364117/1000000)⟩, ⟨134, true, (120297/250000)⟩, ⟨289, true, (342617/1000000)⟩, ⟨129, true, (344199/1000000)⟩, ⟨128, true, (188591/500000)⟩, ⟨249, true, (370013/1000000)⟩, ⟨38, true, (308373/1000000)⟩, ⟨13, true, (331413/1000000)⟩, ⟨124, true, (174561/250000)⟩, ⟨579, true, (48171/500000)⟩, ⟨169, false, (125829/250000)⟩, ⟨569, true, (106021/1000000)⟩, ⟨16, true, (145413/1000000)⟩, ⟨278, true, (156679/500000)⟩, ⟨368, true, (122373/1000000)⟩, ⟨139, true, (383563/1000000)⟩, ⟨24, true, (292681/1000000)⟩, ⟨479, true, (59843/500000)⟩, ⟨279, true, (137077/1000000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 23, 24, 25, 26, 30, 35, 38, 43, 44, 45, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 67, [12, 47, 11, 48, 34], ⟨189, true, (3597/25000)⟩⟩, ⟨.polynomial 68, [14, 48, 12, 52, 30], ⟨259, true, (125109/1000000)⟩⟩, ⟨.polynomial 20, [18, 71, 3, 77, 65, 22, 35], ⟨46, true, (106727/1000000)⟩⟩, ⟨.polynomial 24, [59, 16, 9, 8, 26, 67, 38], ⟨369, true, (5897/50000)⟩⟩, ⟨.polynomial 70, [20, 26, 5, 71, 67, 60, 37], ⟨346, true, (31339/250000)⟩⟩, ⟨.polynomial 28, [26, 52, 15, 54, 31, 53, 39], ⟨789, true, (56899/500000)⟩⟩, ⟨.polynomial 71, [9, 26, 34, 62, 20, 13, 48], ⟨168, true, (166053/1000000)⟩⟩, ⟨.polynomial 31, [31, 52, 23, 75, 83, 32, 47], ⟨279, true, (137169/1000000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (137169/1000000)⟩, ⟨168, true, (166053/1000000)⟩, ⟨789, true, (56899/500000)⟩, ⟨346, true, (31339/250000)⟩, ⟨369, true, (5897/50000)⟩, ⟨46, true, (106727/1000000)⟩, ⟨259, true, (125109/1000000)⟩, ⟨189, true, (3597/25000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [81, 53, 65, 76, 23, 25, 47], ⟨379, true, (197651/1000000)⟩⟩, ⟨.polynomial 33, [74, 54, 62, 1, 25, 26, 43], ⟨479, true, (59931/500000)⟩⟩, ⟨.polynomial 34, [85, 7, 74], ⟨24, true, (292727/1000000)⟩⟩, ⟨.polynomial 35, [83, 8, 6], ⟨34, true, (325083/1000000)⟩⟩, ⟨.polynomial 39, [47, 76, 16], ⟨146, false, (332501/500000)⟩⟩, ⟨.polynomial 40, [48, 13, 63], ⟨247, false, (167321/250000)⟩⟩, ⟨.polynomial 72, [18, 76, 7], ⟨128, true, (188773/500000)⟩⟩, ⟨.polynomial 43, [70, 6, 60], ⟨139, true, (383651/1000000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (383651/1000000)⟩, ⟨128, true, (188773/500000)⟩, ⟨247, false, (167321/250000)⟩, ⟨146, false, (332501/500000)⟩, ⟨34, true, (325083/1000000)⟩, ⟨24, true, (292727/1000000)⟩, ⟨479, true, (59931/500000)⟩, ⟨379, true, (197651/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [22, 54], ⟨69, true, (172701/1000000)⟩⟩, ⟨.polynomial 73, [25, 35], ⟨469, true, (184971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 82, 15, 93, 32, 84, 77], ⟨368, true, (61191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [60, 0, 88, 91, 87, 10, 13], ⟨679, true, (113737/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [58, 65, 88, 91, 9, 36, 33], ⟨247, true, (198163/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [59, 66, 89, 92, 96, 25, 82], ⟨267, true, (9847/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [60, 67, 90, 93, 96, 7, 32], ⟨278, true, (78449/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [61, 68, 91, 94, 11, 32, 81], ⟨347, true, (18463/62500)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (18463/62500)⟩, ⟨278, true, (78449/250000)⟩, ⟨267, true, (9847/100000)⟩, ⟨247, true, (198163/500000)⟩, ⟨679, true, (113737/1000000)⟩, ⟨368, true, (61191/500000)⟩, ⟨469, true, (184971/1000000)⟩, ⟨69, true, (172701/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [62, 69, 92, 95, 21, 32, 6], ⟨467, true, (178747/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [63, 70, 93, 96, 52, 32, 44], ⟨567, true, (162711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 82, 30, 93, 36, 28, 25], ⟨689, true, (19623/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 23, 88, 94, 103, 42, 97], ⟨16, true, (72709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 36, 32, 92, 26, 79, 75], ⟨569, true, (53169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [64, 37, 33, 93, 61, 58], ⟨169, false, (5033/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 80, 30, 9, 28, 81, 77], ⟨579, true, (48203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [17, 6, 9, 95, 47, 31], ⟨126, true, (593/5000)⟩⟩]
def state37 : List Endpoint := [⟨126, true, (593/5000)⟩, ⟨579, true, (48203/500000)⟩, ⟨169, false, (5033/10000)⟩, ⟨569, true, (53169/500000)⟩, ⟨16, true, (72709/500000)⟩, ⟨689, true, (19623/125000)⟩, ⟨567, true, (162711/1000000)⟩, ⟨467, true, (178747/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨126, true, (593/5000)⟩, ⟨579, true, (48203/500000)⟩, ⟨169, false, (5033/10000)⟩, ⟨569, true, (53169/500000)⟩, ⟨16, true, (72709/500000)⟩, ⟨689, true, (19623/125000)⟩, ⟨567, true, (162711/1000000)⟩, ⟨467, true, (178747/1000000)⟩, ⟨347, true, (18463/62500)⟩, ⟨278, true, (78449/250000)⟩, ⟨267, true, (9847/100000)⟩, ⟨679, true, (113737/1000000)⟩, ⟨368, true, (61191/500000)⟩, ⟨469, true, (184971/1000000)⟩, ⟨69, true, (172701/1000000)⟩, ⟨139, true, (383651/1000000)⟩, ⟨146, false, (332501/500000)⟩, ⟨24, true, (292727/1000000)⟩, ⟨479, true, (59931/500000)⟩, ⟨279, true, (137169/1000000)⟩, ⟨168, true, (166053/1000000)⟩, ⟨369, true, (5897/50000)⟩, ⟨124, true, (174561/250000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 21, 22, 24, 25, 28, 48, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [16, 41, 7, 45, 22, 0], ⟨127, true, (57117/500000)⟩⟩, ⟨.polynomial 51, [11, 42], ⟨124, true, (8729/12500)⟩⟩, ⟨.polynomial 52, [69, 6, 53], ⟨13, true, (165709/500000)⟩⟩, ⟨.polynomial 53, [70, 67, 15], ⟨38, true, (154191/500000)⟩⟩, ⟨.polynomial 54, [71, 18, 25], ⟨39, true, (383641/1000000)⟩⟩, ⟨.polynomial 55, [67, 5, 56], ⟨123, true, (1523/5000)⟩⟩, ⟨.polynomial 0, [37, 65, 6], ⟨146, false, (132979/200000)⟩⟩, ⟨.polynomial 1, [38, 6, 52], ⟨247, false, (669261/1000000)⟩⟩]
def state38 : List Endpoint := [⟨247, false, (669261/1000000)⟩, ⟨146, false, (132979/200000)⟩, ⟨123, true, (1523/5000)⟩, ⟨39, true, (383641/1000000)⟩, ⟨38, true, (154191/500000)⟩, ⟨13, true, (165709/500000)⟩, ⟨124, true, (8729/12500)⟩, ⟨127, true, (57117/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [67, 64, 21], ⟨249, true, (370971/1000000)⟩⟩, ⟨.polynomial 57, [9, 66, 29], ⟨128, true, (377653/1000000)⟩⟩, ⟨.polynomial 58, [9, 29, 50], ⟨129, true, (344403/1000000)⟩⟩, ⟨.polynomial 60, [68, 67, 16], ⟨289, true, (42873/125000)⟩⟩, ⟨.polynomial 61, [20, 62, 57], ⟨134, true, (7522/15625)⟩⟩, ⟨.polynomial 62, [58, 20, 54], ⟨146, true, (364747/1000000)⟩⟩, ⟨.polynomial 63, [58, 20, 55], ⟨156, true, (348711/1000000)⟩⟩, ⟨.polynomial 64, [56, 55, 26], ⟨169, true, (299737/1000000)⟩⟩]
def state39 : List Endpoint := [⟨169, true, (299737/1000000)⟩, ⟨156, true, (348711/1000000)⟩, ⟨146, true, (364747/1000000)⟩, ⟨134, true, (7522/15625)⟩, ⟨289, true, (42873/125000)⟩, ⟨129, true, (344403/1000000)⟩, ⟨128, true, (377653/1000000)⟩, ⟨249, true, (370971/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 4, [10, 74, 77, 14, 45], ⟨234, true, (55563/500000)⟩⟩, ⟨.polynomial 5, [15, 27, 76, 16, 9], ⟨126, true, (118619/1000000)⟩⟩, ⟨.polynomial 6, [86, 72, 14, 73, 56], ⟨358, true, (13213/125000)⟩⟩, ⟨.polynomial 8, [15, 72, 14, 73, 57], ⟨389, true, (123197/1000000)⟩⟩, ⟨.polynomial 10, [7, 67, 74, 68, 47], ⟨148, true, (29903/250000)⟩⟩, ⟨.polynomial 17, [19, 62, 3, 66, 14], ⟨127, true, (57133/500000)⟩⟩, ⟨.polynomial 67, [12, 64, 11, 65, 52], ⟨189, true, (143993/1000000)⟩⟩, ⟨.polynomial 68, [14, 65, 12, 69, 48], ⟨259, true, (1958/15625)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (1958/15625)⟩, ⟨189, true, (143993/1000000)⟩, ⟨127, true, (57133/500000)⟩, ⟨148, true, (29903/250000)⟩, ⟨389, true, (123197/1000000)⟩, ⟨358, true, (13213/125000)⟩, ⟨126, true, (118619/1000000)⟩, ⟨234, true, (55563/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 20, [22, 88, 3, 94, 82, 28, 53], ⟨46, true, (106741/1000000)⟩⟩, ⟨.polynomial 24, [76, 16, 9, 8, 40, 84, 56], ⟨369, true, (11807/100000)⟩⟩, ⟨.polynomial 70, [24, 38, 5, 88, 84, 77, 55], ⟨346, true, (125379/1000000)⟩⟩, ⟨.polynomial 28, [36, 69, 15, 71, 46, 70, 57], ⟨789, true, (28479/250000)⟩⟩, ⟨.polynomial 71, [9, 32, 52, 79, 24, 13, 65], ⟨168, true, (166273/1000000)⟩⟩, ⟨.polynomial 31, [46, 69, 27, 92, 100, 47, 64], ⟨279, true, (68603/500000)⟩⟩, ⟨.polynomial 32, [98, 70, 82, 93, 27, 31, 64], ⟨379, true, (49421/250000)⟩⟩, ⟨.polynomial 33, [91, 71, 79, 1, 29, 32, 61], ⟨479, true, (11993/100000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (11993/100000)⟩, ⟨379, true, (49421/250000)⟩, ⟨279, true, (68603/500000)⟩, ⟨168, true, (166273/1000000)⟩, ⟨789, true, (28479/250000)⟩, ⟨346, true, (125379/1000000)⟩, ⟨369, true, (11807/100000)⟩, ⟨46, true, (106741/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [102, 7, 91], ⟨24, true, (292741/1000000)⟩⟩, ⟨.polynomial 35, [100, 8, 6], ⟨34, true, (1016/3125)⟩⟩, ⟨.polynomial 39, [65, 93, 16], ⟨146, false, (166219/250000)⟩⟩, ⟨.polynomial 40, [66, 13, 80], ⟨247, false, (669229/1000000)⟩⟩, ⟨.polynomial 43, [86, 5, 76], ⟨139, true, (95921/250000)⟩⟩, ⟨.polynomial 46, [21, 70], ⟨69, true, (172749/1000000)⟩⟩, ⟨.polynomial 73, [24, 40], ⟨469, true, (185297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 98, 14, 109, 35, 100, 93], ⟨368, true, (122383/1000000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (122383/1000000)⟩, ⟨469, true, (185297/1000000)⟩, ⟨69, true, (172749/1000000)⟩, ⟨139, true, (95921/250000)⟩, ⟨247, false, (669229/1000000)⟩, ⟨146, false, (166219/250000)⟩, ⟨34, true, (1016/3125)⟩, ⟨24, true, (292741/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨368, true, (122383/1000000)⟩, ⟨469, true, (185297/1000000)⟩, ⟨69, true, (172749/1000000)⟩, ⟨139, true, (95921/250000)⟩, ⟨247, false, (669229/1000000)⟩, ⟨146, false, (166219/250000)⟩, ⟨34, true, (1016/3125)⟩, ⟨24, true, (292741/1000000)⟩, ⟨479, true, (11993/100000)⟩, ⟨379, true, (49421/250000)⟩, ⟨279, true, (68603/500000)⟩, ⟨168, true, (166273/1000000)⟩, ⟨789, true, (28479/250000)⟩, ⟨369, true, (11807/100000)⟩, ⟨46, true, (106741/1000000)⟩, ⟨259, true, (1958/15625)⟩, ⟨189, true, (143993/1000000)⟩, ⟨127, true, (57133/500000)⟩, ⟨389, true, (123197/1000000)⟩, ⟨358, true, (13213/125000)⟩, ⟨126, true, (118619/1000000)⟩, ⟨156, true, (348711/1000000)⟩, ⟨146, true, (364747/1000000)⟩, ⟨134, true, (7522/15625)⟩, ⟨289, true, (42873/125000)⟩, ⟨249, true, (370971/1000000)⟩, ⟨13, true, (165709/500000)⟩, ⟨124, true, (8729/12500)⟩, ⟨569, true, (53169/500000)⟩, ⟨16, true, (72709/500000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 31, 37, 38, 43, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [43, 0, 70, 73, 69, 9, 12], ⟨679, true, (56881/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [41, 47, 70, 73, 8, 28, 26], ⟨247, true, (99139/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [42, 48, 71, 74, 78, 22, 64], ⟨267, true, (98497/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [43, 49, 72, 75, 9, 26, 62], ⟨347, true, (295463/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [44, 50, 73, 76, 18, 26, 5], ⟨467, true, (2237/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [45, 51, 74, 77, 35, 26, 33], ⟨567, true, (10189/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [45, 63, 26, 74, 30, 24, 22], ⟨689, true, (157097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 29, 27, 72, 22, 59, 55], ⟨569, true, (53223/500000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (53223/500000)⟩, ⟨689, true, (157097/1000000)⟩, ⟨567, true, (10189/62500)⟩, ⟨467, true, (2237/12500)⟩, ⟨347, true, (295463/1000000)⟩, ⟨267, true, (98497/1000000)⟩, ⟨247, true, (99139/250000)⟩, ⟨679, true, (56881/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [46, 30, 28, 73, 43, 40], ⟨169, false, (100659/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 60, 26, 7, 24, 61, 57], ⟨579, true, (24107/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [14, 5, 7, 75, 37, 27], ⟨126, true, (118657/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [16, 58, 6, 62, 38, 0], ⟨127, true, (4571/40000)⟩⟩, ⟨.polynomial 51, [9, 59], ⟨124, true, (698347/1000000)⟩⟩, ⟨.polynomial 53, [86, 83, 13], ⟨38, true, (308383/1000000)⟩⟩, ⟨.polynomial 54, [87, 16, 27], ⟨39, true, (383819/1000000)⟩⟩, ⟨.polynomial 55, [83, 4, 72], ⟨123, true, (304657/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (304657/1000000)⟩, ⟨39, true, (383819/1000000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨124, true, (698347/1000000)⟩, ⟨127, true, (4571/40000)⟩, ⟨126, true, (118657/1000000)⟩, ⟨579, true, (24107/250000)⟩, ⟨169, false, (100659/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 0, [54, 81, 5], ⟨146, false, (332419/500000)⟩⟩, ⟨.polynomial 1, [55, 5, 68], ⟨247, false, (33461/50000)⟩⟩, ⟨.polynomial 56, [83, 80, 19], ⟨249, true, (371297/1000000)⟩⟩, ⟨.polynomial 57, [8, 82, 30], ⟨128, true, (37793/100000)⟩⟩, ⟨.polynomial 58, [8, 30, 66], ⟨129, true, (344481/1000000)⟩⟩, ⟨.polynomial 60, [84, 83, 14], ⟨289, true, (343097/1000000)⟩⟩, ⟨.polynomial 61, [18, 78, 73], ⟨134, true, (481463/1000000)⟩⟩, ⟨.polynomial 62, [74, 18, 70], ⟨146, true, (2281/6250)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (2281/6250)⟩, ⟨134, true, (481463/1000000)⟩, ⟨289, true, (343097/1000000)⟩, ⟨129, true, (344481/1000000)⟩, ⟨128, true, (37793/100000)⟩, ⟨249, true, (371297/1000000)⟩, ⟨247, false, (33461/50000)⟩, ⟨146, false, (332419/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [74, 18, 71], ⟨156, true, (10907/31250)⟩⟩, ⟨.polynomial 64, [72, 71, 24], ⟨169, true, (149881/500000)⟩⟩, ⟨.polynomial 4, [10, 90, 93, 13, 62], ⟨234, true, (22227/200000)⟩⟩, ⟨.polynomial 5, [14, 24, 92, 15, 9], ⟨126, true, (14833/125000)⟩⟩, ⟨.polynomial 8, [14, 87, 13, 88, 73], ⟨389, true, (123217/1000000)⟩⟩, ⟨.polynomial 10, [6, 82, 89, 83, 63], ⟨148, true, (59811/500000)⟩⟩, ⟨.polynomial 17, [17, 77, 2, 81, 13], ⟨127, true, (57143/500000)⟩⟩, ⟨.polynomial 67, [11, 79, 10, 80, 68], ⟨189, true, (144047/1000000)⟩⟩]
def state46 : List Endpoint := [⟨189, true, (144047/1000000)⟩, ⟨127, true, (57143/500000)⟩, ⟨148, true, (59811/500000)⟩, ⟨389, true, (123217/1000000)⟩, ⟨126, true, (14833/125000)⟩, ⟨234, true, (22227/200000)⟩, ⟨169, true, (149881/500000)⟩, ⟨156, true, (10907/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨189, true, (144047/1000000)⟩, ⟨127, true, (57143/500000)⟩, ⟨148, true, (59811/500000)⟩, ⟨389, true, (123217/1000000)⟩, ⟨126, true, (14833/125000)⟩, ⟨234, true, (22227/200000)⟩, ⟨169, true, (149881/500000)⟩, ⟨156, true, (10907/31250)⟩, ⟨146, true, (2281/6250)⟩, ⟨134, true, (481463/1000000)⟩, ⟨289, true, (343097/1000000)⟩, ⟨129, true, (344481/1000000)⟩, ⟨249, true, (371297/1000000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨124, true, (698347/1000000)⟩, ⟨579, true, (24107/250000)⟩, ⟨169, false, (100659/200000)⟩, ⟨569, true, (53223/500000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨139, true, (95921/250000)⟩, ⟨24, true, (292741/1000000)⟩, ⟨479, true, (11993/100000)⟩, ⟨358, true, (13213/125000)⟩, ⟨13, true, (165709/500000)⟩, ⟨16, true, (72709/500000)⟩, ⟨56, true, (128141/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 19, 22, 23, 24, 32, 35, 39, 40, 51, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 68, [12, 43, 11, 47, 27], ⟨259, true, (125383/1000000)⟩⟩, ⟨.polynomial 20, [15, 66, 3, 72, 60, 25, 32], ⟨46, true, (21349/200000)⟩⟩, ⟨.polynomial 24, [54, 14, 8, 7, 21, 62, 35], ⟨369, true, (23623/200000)⟩⟩, ⟨.polynomial 70, [17, 21, 5, 66, 62, 55, 34], ⟨346, true, (25077/200000)⟩⟩, ⟨.polynomial 71, [26, 28, 30, 56, 17, 11, 43], ⟨168, true, (10399/62500)⟩⟩, ⟨.polynomial 31, [25, 46, 19, 69, 77, 26, 42], ⟨279, true, (137219/1000000)⟩⟩, ⟨.polynomial 33, [67, 47, 55, 0, 20, 21, 38], ⟨479, true, (59977/500000)⟩⟩, ⟨.polynomial 34, [78, 5, 67], ⟨24, true, (58549/200000)⟩⟩]
def state47 : List Endpoint := [⟨24, true, (58549/200000)⟩, ⟨479, true, (59977/500000)⟩, ⟨279, true, (137219/1000000)⟩, ⟨168, true, (10399/62500)⟩, ⟨346, true, (25077/200000)⟩, ⟨369, true, (23623/200000)⟩, ⟨46, true, (21349/200000)⟩, ⟨259, true, (125383/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [76, 6, 4], ⟨34, true, (32513/100000)⟩⟩, ⟨.polynomial 39, [42, 69, 13], ⟨146, false, (664831/1000000)⟩⟩, ⟨.polynomial 40, [43, 11, 56], ⟨247, false, (669209/1000000)⟩⟩, ⟨.polynomial 72, [15, 69, 6], ⟨128, true, (5907/15625)⟩⟩, ⟨.polynomial 46, [18, 47], ⟨69, true, (43191/250000)⟩⟩, ⟨.polynomial 73, [21, 29], ⟨469, true, (185407/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [49, 55, 78, 81, 6, 28, 26], ⟨247, true, (198317/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [50, 56, 79, 82, 86, 19, 72], ⟨267, true, (49253/500000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (49253/500000)⟩, ⟨247, true, (198317/500000)⟩, ⟨469, true, (185407/1000000)⟩, ⟨69, true, (43191/250000)⟩, ⟨128, true, (5907/15625)⟩, ⟨247, false, (669209/1000000)⟩, ⟨146, false, (664831/1000000)⟩, ⟨34, true, (32513/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [51, 57, 80, 83, 86, 4, 26], ⟨278, true, (314007/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [52, 58, 81, 84, 8, 26, 71], ⟨347, true, (295477/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [53, 59, 82, 85, 16, 26, 4], ⟨467, true, (179031/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [54, 60, 83, 86, 44, 26, 36], ⟨567, true, (163153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [54, 72, 24, 83, 30, 23, 20], ⟨689, true, (31427/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 29, 25, 81, 51, 48], ⟨169, false, (503293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 68, 23, 7, 21, 69, 65], ⟨579, true, (19287/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [12, 4, 7, 83, 37, 24], ⟨126, true, (118677/1000000)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (118677/1000000)⟩, ⟨579, true, (19287/200000)⟩, ⟨169, false, (503293/1000000)⟩, ⟨689, true, (31427/200000)⟩, ⟨567, true, (163153/1000000)⟩, ⟨467, true, (179031/1000000)⟩, ⟨347, true, (295477/1000000)⟩, ⟨278, true, (314007/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [14, 66, 5, 70, 38, 0], ⟨127, true, (114289/1000000)⟩⟩, ⟨.polynomial 51, [9, 67], ⟨124, true, (174589/250000)⟩⟩, ⟨.polynomial 54, [94, 13, 23], ⟨39, true, (383879/1000000)⟩⟩, ⟨.polynomial 0, [60, 87, 3], ⟨146, false, (332409/500000)⟩⟩, ⟨.polynomial 1, [61, 3, 74], ⟨247, false, (334603/500000)⟩⟩, ⟨.polynomial 56, [89, 86, 15], ⟨249, true, (371407/1000000)⟩⟩, ⟨.polynomial 57, [6, 88, 25], ⟨128, true, (378061/1000000)⟩⟩, ⟨.polynomial 58, [6, 25, 72], ⟨129, true, (86127/250000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (86127/250000)⟩, ⟨128, true, (378061/1000000)⟩, ⟨249, true, (371407/1000000)⟩, ⟨247, false, (334603/500000)⟩, ⟨146, false, (332409/500000)⟩, ⟨39, true, (383879/1000000)⟩, ⟨124, true, (174589/250000)⟩, ⟨127, true, (114289/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨129, true, (86127/250000)⟩, ⟨128, true, (378061/1000000)⟩, ⟨249, true, (371407/1000000)⟩, ⟨247, false, (334603/500000)⟩, ⟨146, false, (332409/500000)⟩, ⟨39, true, (383879/1000000)⟩, ⟨124, true, (174589/250000)⟩, ⟨127, true, (114289/1000000)⟩, ⟨579, true, (19287/200000)⟩, ⟨169, false, (503293/1000000)⟩, ⟨689, true, (31427/200000)⟩, ⟨567, true, (163153/1000000)⟩, ⟨467, true, (179031/1000000)⟩, ⟨347, true, (295477/1000000)⟩, ⟨278, true, (314007/1000000)⟩, ⟨267, true, (49253/500000)⟩, ⟨24, true, (58549/200000)⟩, ⟨479, true, (59977/500000)⟩, ⟨279, true, (137219/1000000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨358, true, (13213/125000)⟩, ⟨13, true, (165709/500000)⟩, ⟨16, true, (72709/500000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 26, 45, 50, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [56, 55, 10], ⟨289, true, (68627/200000)⟩⟩, ⟨.polynomial 61, [14, 50, 45], ⟨134, true, (481477/1000000)⟩⟩, ⟨.polynomial 62, [46, 14, 42], ⟨146, true, (365031/1000000)⟩⟩, ⟨.polynomial 63, [46, 14, 43], ⟨156, true, (349153/1000000)⟩⟩, ⟨.polynomial 5, [10, 19, 62, 11, 7], ⟨126, true, (118679/1000000)⟩⟩, ⟨.polynomial 8, [24, 57, 10, 58, 43], ⟨389, true, (15403/125000)⟩⟩, ⟨.polynomial 10, [4, 52, 59, 53, 33], ⟨148, true, (957/8000)⟩⟩, ⟨.polynomial 17, [13, 47, 2, 51, 11], ⟨127, true, (114293/1000000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (114293/1000000)⟩, ⟨148, true, (957/8000)⟩, ⟨389, true, (15403/125000)⟩, ⟨126, true, (118679/1000000)⟩, ⟨156, true, (349153/1000000)⟩, ⟨146, true, (365031/1000000)⟩, ⟨134, true, (481477/1000000)⟩, ⟨289, true, (68627/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 67, [9, 49, 8, 50, 38], ⟨189, true, (144069/1000000)⟩⟩, ⟨.polynomial 68, [11, 50, 9, 54, 34], ⟨259, true, (125407/1000000)⟩⟩, ⟨.polynomial 20, [16, 72, 3, 78, 67, 33, 39], ⟨46, true, (106747/1000000)⟩⟩, ⟨.polynomial 70, [17, 31, 4, 71, 68, 61, 40], ⟨346, true, (125387/1000000)⟩⟩, ⟨.polynomial 28, [26, 53, 11, 55, 30, 54, 42], ⟨789, true, (113971/1000000)⟩⟩, ⟨.polynomial 71, [34, 36, 37, 63, 32, 9, 50], ⟨168, true, (166429/1000000)⟩⟩, ⟨.polynomial 31, [30, 53, 20, 75, 83, 31, 49], ⟨279, true, (17153/125000)⟩⟩, ⟨.polynomial 32, [81, 54, 66, 76, 37, 23, 49], ⟨379, true, (98849/500000)⟩⟩]
def state52 : List Endpoint := [⟨379, true, (98849/500000)⟩, ⟨279, true, (17153/125000)⟩, ⟨168, true, (166429/1000000)⟩, ⟨789, true, (113971/1000000)⟩, ⟨346, true, (125387/1000000)⟩, ⟨46, true, (106747/1000000)⟩, ⟨259, true, (125407/1000000)⟩, ⟨189, true, (144069/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 34, [84, 5, 74], ⟨24, true, (292747/1000000)⟩⟩, ⟨.polynomial 35, [82, 6, 5], ⟨34, true, (162567/500000)⟩⟩, ⟨.polynomial 39, [49, 76, 13], ⟨146, false, (41551/62500)⟩⟩, ⟨.polynomial 40, [50, 11, 63], ⟨247, false, (334601/500000)⟩⟩, ⟨.polynomial 72, [15, 76, 6], ⟨128, true, (94527/250000)⟩⟩, ⟨.polynomial 43, [70, 5, 60], ⟨139, true, (191849/500000)⟩⟩, ⟨.polynomial 73, [19, 31], ⟨469, true, (185443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [59, 43, 85, 88, 84, 7, 10], ⟨679, true, (56887/500000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (56887/500000)⟩, ⟨469, true, (185443/1000000)⟩, ⟨139, true, (191849/500000)⟩, ⟨128, true, (94527/250000)⟩, ⟨247, false, (334601/500000)⟩, ⟨146, false, (41551/62500)⟩, ⟨34, true, (162567/500000)⟩, ⟨24, true, (292747/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨679, true, (56887/500000)⟩, ⟨469, true, (185443/1000000)⟩, ⟨139, true, (191849/500000)⟩, ⟨128, true, (94527/250000)⟩, ⟨247, false, (334601/500000)⟩, ⟨146, false, (41551/62500)⟩, ⟨34, true, (162567/500000)⟩, ⟨24, true, (292747/1000000)⟩, ⟨279, true, (17153/125000)⟩, ⟨46, true, (106747/1000000)⟩, ⟨259, true, (125407/1000000)⟩, ⟨189, true, (144069/1000000)⟩, ⟨127, true, (114293/1000000)⟩, ⟨389, true, (15403/125000)⟩, ⟨126, true, (118679/1000000)⟩, ⟨146, true, (365031/1000000)⟩, ⟨134, true, (481477/1000000)⟩, ⟨289, true, (68627/200000)⟩, ⟨249, true, (371407/1000000)⟩, ⟨124, true, (174589/250000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨13, true, (165709/500000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 16, 18, 19, 21, 22, 23, 26, 30, 43, 44, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [30, 33, 53, 56, 7, 19, 18], ⟨247, true, (396661/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [31, 34, 54, 57, 61, 15, 48], ⟨267, true, (9851/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [32, 35, 55, 58, 61, 5, 19], ⟨278, true, (78507/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [33, 36, 56, 59, 9, 19, 47], ⟨347, true, (295481/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [34, 37, 57, 60, 13, 19, 5], ⟨467, true, (35811/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [34, 47, 19, 57, 22, 18, 16], ⟨689, true, (157149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [34, 21, 20, 56, 31, 29], ⟨169, false, (125823/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [35, 45, 19, 6, 17, 46, 42], ⟨579, true, (48219/500000)⟩⟩]
def state54 : List Endpoint := [⟨579, true, (48219/500000)⟩, ⟨169, false, (125823/250000)⟩, ⟨689, true, (157149/1000000)⟩, ⟨467, true, (35811/200000)⟩, ⟨347, true, (295481/1000000)⟩, ⟨278, true, (78507/250000)⟩, ⟨267, true, (9851/100000)⟩, ⟨247, true, (396661/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [12, 3, 6, 58, 27, 20], ⟨126, true, (23737/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [14, 43, 4, 47, 28, 0], ⟨127, true, (57147/500000)⟩⟩, ⟨.polynomial 51, [8, 44], ⟨124, true, (17459/25000)⟩⟩, ⟨.polynomial 55, [63, 2, 53], ⟨123, true, (60937/200000)⟩⟩, ⟨.polynomial 0, [40, 62, 3], ⟨146, false, (66481/100000)⟩⟩, ⟨.polynomial 56, [63, 60, 14], ⟨249, true, (371443/1000000)⟩⟩, ⟨.polynomial 58, [4, 22, 47], ⟨129, true, (172259/500000)⟩⟩, ⟨.polynomial 60, [63, 62, 9], ⟨289, true, (343149/1000000)⟩⟩]
def state55 : List Endpoint := [⟨289, true, (343149/1000000)⟩, ⟨129, true, (172259/500000)⟩, ⟨249, true, (371443/1000000)⟩, ⟨146, false, (66481/100000)⟩, ⟨123, true, (60937/200000)⟩, ⟨124, true, (17459/25000)⟩, ⟨127, true, (57147/500000)⟩, ⟨126, true, (23737/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 61, [12, 57, 54], ⟨134, true, (481481/1000000)⟩⟩, ⟨.polynomial 62, [55, 12, 51], ⟨146, true, (73011/200000)⟩⟩, ⟨.polynomial 64, [52, 51, 18], ⟨169, true, (149887/500000)⟩⟩, ⟨.polynomial 4, [7, 68, 70, 8, 45], ⟨234, true, (5557/50000)⟩⟩, ⟨.polynomial 17, [9, 54, 11, 58, 7], ⟨127, true, (14287/125000)⟩⟩, ⟨.polynomial 68, [7, 56, 6, 60, 44], ⟨259, true, (25083/200000)⟩⟩, ⟨.polynomial 24, [64, 8, 3, 2, 24, 72, 50], ⟨369, true, (23627/200000)⟩⟩, ⟨.polynomial 28, [20, 58, 7, 60, 31, 59, 50], ⟨789, true, (14247/125000)⟩⟩]
def state56 : List Endpoint := [⟨789, true, (14247/125000)⟩, ⟨369, true, (23627/200000)⟩, ⟨259, true, (25083/200000)⟩, ⟨127, true, (14287/125000)⟩, ⟨234, true, (5557/50000)⟩, ⟨169, true, (149887/500000)⟩, ⟨146, true, (73011/200000)⟩, ⟨134, true, (481481/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨789, true, (14247/125000)⟩, ⟨369, true, (23627/200000)⟩, ⟨259, true, (25083/200000)⟩, ⟨127, true, (14287/125000)⟩, ⟨169, true, (149887/500000)⟩, ⟨146, true, (73011/200000)⟩, ⟨134, true, (481481/1000000)⟩, ⟨249, true, (371443/1000000)⟩, ⟨124, true, (17459/25000)⟩, ⟨126, true, (23737/200000)⟩, ⟨579, true, (48219/500000)⟩, ⟨169, false, (125823/250000)⟩, ⟨24, true, (292747/1000000)⟩, ⟨46, true, (106747/1000000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨13, true, (165709/500000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 5, 6, 7, 10, 13, 15, 16, 17, 31, 33, 44, 45, 46, 48, 52, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 32, [41, 22, 30, 36, 16, 10, 20], ⟨379, true, (1977/10000)⟩⟩, ⟨.polynomial 40, [19, 4, 26], ⟨247, false, (669199/1000000)⟩⟩, ⟨.polynomial 46, [6, 21], ⟨69, true, (172771/1000000)⟩⟩, ⟨.polynomial 73, [8, 14], ⟨469, true, (11591/62500)⟩⟩, ⟨.polynomial 74, [10], ⟨145, false, (518519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [26, 20, 42, 45, 41, 4, 5], ⟨679, true, (4551/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [25, 28, 42, 45, 18, 14, 13], ⟨247, true, (396669/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [26, 29, 43, 46, 49, 16, 40], ⟨267, true, (98511/1000000)⟩⟩]
def state57 : List Endpoint := [⟨267, true, (98511/1000000)⟩, ⟨247, true, (396669/1000000)⟩, ⟨679, true, (4551/40000)⟩, ⟨145, false, (518519/1000000)⟩, ⟨469, true, (11591/62500)⟩, ⟨69, true, (172771/1000000)⟩, ⟨247, false, (669199/1000000)⟩, ⟨379, true, (1977/10000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [27, 30, 44, 47, 21, 13, 4], ⟨467, true, (179063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [27, 34, 12, 2, 11, 35, 33], ⟨579, true, (96439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [8, 1, 2, 44, 18, 13], ⟨126, true, (118687/1000000)⟩⟩, ⟨.polynomial 51, [3, 34], ⟨124, true, (698361/1000000)⟩⟩, ⟨.polynomial 54, [52, 9, 13], ⟨39, true, (191953/500000)⟩⟩, ⟨.polynomial 55, [48, 2, 42], ⟨123, true, (304687/1000000)⟩⟩, ⟨.polynomial 76, [49, 6, 41], ⟨237, true, (284511/1000000)⟩⟩, ⟨.polynomial 64, [38, 37, 9], ⟨169, true, (11991/40000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (11991/40000)⟩, ⟨237, true, (284511/1000000)⟩, ⟨123, true, (304687/1000000)⟩, ⟨39, true, (191953/500000)⟩, ⟨124, true, (698361/1000000)⟩, ⟨126, true, (118687/1000000)⟩, ⟨579, true, (96439/1000000)⟩, ⟨467, true, (179063/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨169, true, (11991/40000)⟩, ⟨237, true, (284511/1000000)⟩, ⟨123, true, (304687/1000000)⟩, ⟨39, true, (191953/500000)⟩, ⟨124, true, (698361/1000000)⟩, ⟨579, true, (96439/1000000)⟩, ⟨267, true, (98511/1000000)⟩, ⟨679, true, (4551/40000)⟩, ⟨145, false, (518519/1000000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨13, true, (165709/500000)⟩, ⟨139, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 6, 8, 10, 11, 30, 32, 33, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 59, 60] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 11, [19, 12, 17, 14, 8], ⟨359, true, (117151/1000000)⟩⟩, ⟨.polynomial 75, [4, 13, 25, 0, 12], ⟨59, true, (99113/1000000)⟩⟩, ⟨.polynomial 69, [7, 12, 24, 19, 0, 17, 13], ⟨57, true, (13107/100000)⟩⟩]
def state59 : List Endpoint := [⟨57, true, (13107/100000)⟩, ⟨59, true, (99113/1000000)⟩, ⟨359, true, (117151/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-308383/1000000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-11991/40000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-284511/1000000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-98511/1000000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-4551/40000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-13107/100000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-304687/1000000),[])]
def factor27 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-698361/1000000),[])]
def factor30 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,7) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 9]), (1,[0, 8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (308383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((308383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (11991/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((11991/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have he := hb (⟨237, true, (284511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((284511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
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
  · have he := hb (⟨267, true, (98511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((98511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (4551/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((4551/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (13107/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((13107/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (304687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((304687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (698361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((698361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((70477/500000),(146031/500000)), ((30843/200000),(401417/1000000)), ((692551/1000000),(798897/1000000)), ((120477/200000),(744007/1000000)), ((692551/1000000),(798897/1000000)), ((127611/200000),(744007/1000000)), ((142829/500000),(522803/1000000)), ((163309/1000000),(31537/100000)), ((18569/125000),(265069/1000000)), ((260749/500000),(673773/1000000)), ((45273/50000),1), ((37487/125000),(91971/200000)), ((217803/500000),(8468/15625)), ((941183/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(260199/500000)), ((529671/1000000),(869367/1000000)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((43301/200000),(161721/250000)), ((31/251),(134121/250000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((370523/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(8229/50000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨1,12,true,(370523/1000000)⟩, ⟨2,2,false,(869367/1000000)⟩, ⟨2,10,true,(724089/1000000)⟩, ⟨3,4,true,(151977/250000)⟩, ⟨3,5,false,(204049/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(506237/1000000)), ((529671/1000000),(869367/1000000)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((43301/200000),(622613/1000000)), ((7793/62500),(505959/1000000)), ((134259/1000000),(110777/200000)), ((381453/1000000),(156699/200000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(879949/1000000)⟩, ⟨4,7,true,(7793/62500)⟩, ⟨5,7,false,(527711/1000000)⟩, ⟨6,6,false,(622613/1000000)⟩, ⟨6,7,false,(505959/1000000)⟩, ⟨7,1,false,(506237/1000000)⟩, ⟨7,9,true,(381453/1000000)⟩, ⟨8,8,true,(134259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(506237/1000000)), ((529671/1000000),(869367/1000000)), ((23343/55000),(204049/250000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((5019/20000),(622613/1000000)), ((7793/62500),(84277/200000)), ((134259/1000000),(177667/500000)), ((461527/1000000),(752069/1000000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨9,6,true,(5019/20000)⟩, ⟨10,8,false,(95767/200000)⟩, ⟨11,9,false,(752069/1000000)⟩, ⟨12,9,true,(407303/1000000)⟩, ⟨13,7,false,(84277/200000)⟩, ⟨14,8,false,(177667/500000)⟩, ⟨14,9,true,(461527/1000000)⟩, ⟨15,3,false,(204049/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7793/62500),(48971/125000)), ((27183/200000),(506237/1000000)), ((151977/250000),(428639/500000)), ((23343/55000),(808939/1000000)), ((151977/250000),(428639/500000)), ((76029/125000),(808939/1000000)), ((5019/20000),(622613/1000000)), ((7793/62500),(84277/200000)), ((134259/1000000),(177667/500000)), ((461527/1000000),(752069/1000000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨16,2,true,(151977/250000)⟩, ⟨16,4,false,(869367/1000000)⟩, ⟨17,0,true,(7793/62500)⟩, ⟨18,2,false,(428639/500000)⟩, ⟨19,4,false,(428639/500000)⟩, ⟨20,3,false,(808939/1000000)⟩, ⟨21,5,false,(808939/1000000)⟩, ⟨22,1,true,(27183/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64461/500000),(324213/1000000)), ((136761/1000000),(120157/250000)), ((151977/250000),(428639/500000)), ((430513/1000000),(808939/1000000)), ((151977/250000),(428639/500000)), ((38353/62500),(808939/1000000)), ((5019/20000),(622613/1000000)), ((7793/62500),(84277/200000)), ((134259/1000000),(177667/500000)), ((461527/1000000),(752069/1000000)), ((724089/1000000),1), ((1273/5000),(31657/55000)), ((410283/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨23,3,true,(430513/1000000)⟩, ⟨24,0,true,(64461/500000)⟩, ⟨25,1,true,(136761/1000000)⟩, ⟨0,11,true,(1273/5000)⟩, ⟨1,0,false,(324213/1000000)⟩, ⟨1,5,true,(38353/62500)⟩, ⟨1,12,true,(410283/1000000)⟩, ⟨26,1,false,(120157/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64461/500000),(324213/1000000)), ((136761/1000000),(120157/250000)), ((151977/250000),(832233/1000000)), ((491789/1000000),(808939/1000000)), ((162749/250000),(428639/500000)), ((38353/62500),(98993/125000)), ((5019/20000),(622613/1000000)), ((66861/500000),(84277/200000)), ((134259/1000000),(177667/500000)), ((461527/1000000),(752069/1000000)), ((846277/1000000),1), ((1273/5000),(2287/4000)), ((410283/1000000),(31657/55000)), ((453517/500000),1)]
def cutGroup5 : List Cut := [⟨2,2,false,(832233/1000000)⟩, ⟨2,3,true,(491789/1000000)⟩, ⟨2,10,true,(846277/1000000)⟩, ⟨2,11,false,(2287/4000)⟩, ⟨3,4,true,(162749/250000)⟩, ⟨3,5,false,(98993/125000)⟩, ⟨3,13,true,(453517/500000)⟩, ⟨4,7,true,(66861/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64461/500000),(324213/1000000)), ((136761/1000000),(453929/1000000)), ((151977/250000),(832233/1000000)), ((491789/1000000),(808939/1000000)), ((162749/250000),(428639/500000)), ((38353/62500),(98993/125000)), ((26837/100000),(143569/250000)), ((151707/1000000),(382297/1000000)), ((70133/500000),(153301/500000)), ((461527/1000000),(704983/1000000)), ((846277/1000000),1), ((1273/5000),(2287/4000)), ((410283/1000000),(31657/55000)), ((453517/500000),1)]
def cutGroup6 : List Cut := [⟨6,6,false,(143569/250000)⟩, ⟨7,1,false,(453929/1000000)⟩, ⟨8,8,true,(70133/500000)⟩, ⟨9,6,true,(26837/100000)⟩, ⟨11,9,false,(704983/1000000)⟩, ⟨27,7,true,(151707/1000000)⟩, ⟨13,7,false,(382297/1000000)⟩, ⟨14,8,false,(153301/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((66861/500000),(324213/1000000)), ((136761/1000000),(453929/1000000)), ((162749/250000),(826927/1000000)), ((32567/62500),(98993/125000)), ((162749/250000),(832233/1000000)), ((38353/62500),(98993/125000)), ((33907/125000),(143569/250000)), ((151707/1000000),(382297/1000000)), ((70133/500000),(153301/500000)), ((480119/1000000),(704983/1000000)), ((846277/1000000),1), ((1273/5000),(2287/4000)), ((410283/1000000),(31657/55000)), ((453517/500000),1)]
def cutGroup7 : List Cut := [⟨14,9,true,(480119/1000000)⟩, ⟨28,6,true,(33907/125000)⟩, ⟨15,3,false,(98993/125000)⟩, ⟨16,2,true,(162749/250000)⟩, ⟨16,4,false,(832233/1000000)⟩, ⟨17,0,true,(66861/500000)⟩, ⟨18,2,false,(826927/1000000)⟩, ⟨18,3,true,(32567/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((68151/500000),(324213/1000000)), ((72601/500000),(453929/1000000)), ((162749/250000),(826927/1000000)), ((32567/62500),(194197/250000)), ((162749/250000),(826927/1000000)), ((38353/62500),(194197/250000)), ((33907/125000),(143569/250000)), ((151707/1000000),(382297/1000000)), ((70133/500000),(153301/500000)), ((480119/1000000),(704983/1000000)), ((846277/1000000),1), ((37487/125000),(16421/31250)), ((410283/1000000),(31657/55000)), ((453517/500000),1)]
def cutGroup8 : List Cut := [⟨18,11,false,(16421/31250)⟩, ⟨19,4,false,(826927/1000000)⟩, ⟨20,3,false,(194197/250000)⟩, ⟨21,5,false,(194197/250000)⟩, ⟨22,1,true,(144619/1000000)⟩, ⟨24,0,true,(68151/500000)⟩, ⟨25,1,true,(72601/500000)⟩, ⟨0,11,true,(37487/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((68151/500000),(146031/500000)), ((72601/500000),(6792/15625)), ((162749/250000),(201247/250000)), ((17699/31250),(194197/250000)), ((162749/250000),(826927/1000000)), ((127611/200000),(194197/250000)), ((33907/125000),(143569/250000)), ((151707/1000000),(382297/1000000)), ((70133/500000),(153301/500000)), ((480119/1000000),(704983/1000000)), ((45273/50000),1), ((37487/125000),(16421/31250)), ((217803/500000),(31657/55000)), ((453517/500000),1)]
def cutGroup9 : List Cut := [⟨1,0,false,(146031/500000)⟩, ⟨1,5,true,(155257/250000)⟩, ⟨1,12,true,(217803/500000)⟩, ⟨26,1,false,(6792/15625)⟩, ⟨29,5,true,(127611/200000)⟩, ⟨2,2,false,(201247/250000)⟩, ⟨2,3,true,(17699/31250)⟩, ⟨2,10,true,(45273/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((68151/500000),(146031/500000)), ((72601/500000),(401417/1000000)), ((162749/250000),(201247/250000)), ((17699/31250),(194197/250000)), ((692551/1000000),(826927/1000000)), ((127611/200000),(95293/125000)), ((33907/125000),(522803/1000000)), ((151707/1000000),(382297/1000000)), ((18569/125000),(153301/500000)), ((480119/1000000),(704983/1000000)), ((45273/50000),1), ((37487/125000),(127579/250000)), ((217803/500000),(284991/500000)), ((941183/1000000),1)]
def cutGroup10 : List Cut := [⟨2,11,false,(127579/250000)⟩, ⟨3,4,true,(692551/1000000)⟩, ⟨3,5,false,(95293/125000)⟩, ⟨3,12,false,(284991/500000)⟩, ⟨3,13,true,(941183/1000000)⟩, ⟨6,6,false,(522803/1000000)⟩, ⟨7,1,false,(401417/1000000)⟩, ⟨8,8,true,(18569/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((68151/500000),(146031/500000)), ((72601/500000),(401417/1000000)), ((162749/250000),(201247/250000)), ((17699/31250),(95293/125000)), ((692551/1000000),(826927/1000000)), ((127611/200000),(95293/125000)), ((142829/500000),(522803/1000000)), ((163309/1000000),(31537/100000)), ((18569/125000),(265069/1000000)), ((509237/1000000),(673773/1000000)), ((45273/50000),1), ((37487/125000),(127579/250000)), ((217803/500000),(284991/500000)), ((941183/1000000),1)]
def cutGroup11 : List Cut := [⟨30,9,true,(96081/200000)⟩, ⟨9,6,true,(142829/500000)⟩, ⟨11,9,false,(673773/1000000)⟩, ⟨27,7,true,(163309/1000000)⟩, ⟨13,7,false,(31537/100000)⟩, ⟨14,8,false,(265069/1000000)⟩, ⟨14,9,true,(509237/1000000)⟩, ⟨15,3,false,(95293/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((70477/500000),(146031/500000)), ((72601/500000),(401417/1000000)), ((692551/1000000),(798897/1000000)), ((120477/200000),(744007/1000000)), ((692551/1000000),(798897/1000000)), ((127611/200000),(95293/125000)), ((142829/500000),(522803/1000000)), ((163309/1000000),(31537/100000)), ((18569/125000),(265069/1000000)), ((509237/1000000),(673773/1000000)), ((45273/50000),1), ((37487/125000),(91971/200000)), ((217803/500000),(284991/500000)), ((941183/1000000),1)]
def cutGroup12 : List Cut := [⟨16,2,true,(692551/1000000)⟩, ⟨16,4,false,(201247/250000)⟩, ⟨17,0,true,(70477/500000)⟩, ⟨18,2,false,(798897/1000000)⟩, ⟨18,3,true,(120477/200000)⟩, ⟨18,11,false,(91971/200000)⟩, ⟨19,4,false,(798897/1000000)⟩, ⟨20,3,false,(744007/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨20,12,false,(565003/1000000)⟩, ⟨21,5,false,(744007/1000000)⟩, ⟨21,12,false,(8468/15625)⟩, ⟨22,1,true,(30843/200000)⟩, ⟨31,9,true,(260749/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10114126273/50000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-21927878159/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2681334313/20000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-163268397843/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-11206219811/31250000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-2654486677/15625000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((9362393007/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-151873818111/500000000000))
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
            [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((-17945421859/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-42437/250000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-213741/500000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-30403661699/100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-36303514531/125000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-22135162261/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1388043877/6250000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-300358929233/1000000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-115387820423/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-59176245469/250000000000))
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
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-51931972819/250000000000))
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
  exact ht20

def seeds : List Endpoint := [⟨127, false, (186382055173/1000000000000)⟩, ⟨249, false, (135255856493/200000000000)⟩, ⟨124, false, (744007/1000000)⟩, ⟨19, false, (1276663201/3906250000)⟩, ⟨38, false, (426111324321/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (6493749417/20000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (124204337181/250000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨49, true, (1263089073/3125000000)⟩, ⟨39, true, (576773357243/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,1,7) false (186382055173/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((186382055173/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (135255856493/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((135255856493/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (744007/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((744007/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (1276663201/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((1276663201/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (426111324321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((426111324321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (6493749417/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-6493749417/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (124204337181/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-124204337181/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (1263089073/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-1263089073/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (576773357243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-576773357243/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 11, 10], ⟨146, false, (558007/1000000)⟩⟩, ⟨.polynomial 1, [20, 14, 19, 16, 5], ⟨69, true, (117157/500000)⟩⟩, ⟨.polynomial 2, [14, 10, 13, 11, 3], ⟨126, true, (70043/500000)⟩⟩, ⟨.polynomial 3, [15, 9, 0, 10, 2], ⟨127, true, (34753/250000)⟩⟩, ⟨.polynomial 3, [16, 10, 1, 11, 4], ⟨146, true, (104047/250000)⟩⟩, ⟨.polynomial 4, [0, 19, 11, 22, 12, 3, 8], ⟨467, true, (300117/1000000)⟩⟩, ⟨.polynomial 5, [8, 2, 13], ⟨247, false, (102399/200000)⟩⟩, ⟨.polynomial 6, [14, 1, 13], ⟨146, true, (486117/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (486117/1000000)⟩, ⟨247, false, (102399/200000)⟩, ⟨467, true, (300117/1000000)⟩, ⟨146, true, (104047/250000)⟩, ⟨127, true, (34753/250000)⟩, ⟨126, true, (70043/500000)⟩, ⟨69, true, (117157/500000)⟩, ⟨146, false, (558007/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [11, 13, 22, 24, 28, 5, 16], ⟨267, true, (53199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,7, false⟩, [11, 1, 6, 20, 2, 5], ⟨267, false, (19219/200000)⟩⟩]
def state1 : List Endpoint := [⟨267, false, (19219/200000)⟩, ⟨267, true, (53199/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 1) (u := 0) (low := (53199/500000)) (high := (19219/200000))
    hstate1 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpmp
