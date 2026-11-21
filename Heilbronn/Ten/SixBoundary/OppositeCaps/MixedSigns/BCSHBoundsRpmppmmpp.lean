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

/-! The scalar contradiction of the BC/SH route BoundsRpmppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmpp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,0) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb19 := (Bracket.fact (2,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (0,6,9) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((1778931/3137500))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 67, 56], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [5, 49, 47], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [6, 47, 30], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [69, 59, 68, 60, 12], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [53, 48, 52, 49, 1], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 5, [76, 38, 70, 56, 10], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [0, 45, 71, 46, 26], ⟨389, true, (3229/31250)⟩⟩, ⟨.polynomial 7, [3, 42, 72, 44, 25], ⟨369, true, (28287/200000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (28287/200000)⟩, ⟨389, true, (3229/31250)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (105997/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨247, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨369, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 48, 59, 49, 16], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 9, [58, 33, 4, 37, 7], ⟨127, true, (26937/250000)⟩⟩, ⟨.polynomial 10, [6, 33, 66, 47, 9], ⟨16, true, (29289/250000)⟩⟩, ⟨.polynomial 11, [73, 36, 65, 41, 23], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [77, 33, 67, 4, 22], ⟨379, true, (137031/1000000)⟩⟩, ⟨.polynomial 13, [69, 6, 67, 5, 30], ⟨689, true, (37823/250000)⟩⟩, ⟨.polynomial 14, [74, 2, 68, 43, 28], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 15, [70, 1, 69, 36, 25], ⟨789, true, (17331/125000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (17331/125000)⟩, ⟨589, true, (55607/500000)⟩, ⟨689, true, (37823/250000)⟩, ⟨379, true, (137031/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨16, true, (29289/250000)⟩, ⟨127, true, (26937/250000)⟩, ⟨138, true, (100951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 70, 39, 10, 51, 73, 27], ⟨369, true, (39047/250000)⟩⟩, ⟨.polynomial 17, [81, 7, 48, 86, 78, 66, 20], ⟨47, true, (13799/125000)⟩⟩, ⟨.polynomial 18, [81, 9, 75, 59, 80, 55, 36], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 19, [67, 55, 63, 60, 66, 56, 26], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 20, [14, 41, 13, 78, 74, 54, 37], ⟨678, true, (24779/250000)⟩⟩, ⟨.polynomial 21, [17, 10, 58], ⟨13, true, (62679/200000)⟩⟩, ⟨.polynomial 22, [18, 80, 56], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 23, [40, 78, 10], ⟨37, false, (609299/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, false, (609299/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (62679/200000)⟩, ⟨678, true, (24779/250000)⟩, ⟨467, true, (14257/125000)⟩, ⟨468, true, (14397/125000)⟩, ⟨47, true, (13799/125000)⟩, ⟨369, true, (39047/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 81, 5], ⟨48, true, (37647/125000)⟩⟩, ⟨.polynomial 25, [73, 69, 5], ⟨247, true, (37507/125000)⟩⟩, ⟨.polynomial 26, [54, 6, 50], ⟨146, true, (37507/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [45, 64, 16, 23, 91, 69, 59], ⟨456, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [4, 62, 86, 24, 82, 21, 12], ⟨689, true, (199469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [46, 12, 85, 25, 4, 69, 17], ⟨468, true, (66499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [47, 17, 85, 7, 24, 39], ⟨78, false, (156377/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 59, 90, 13, 91, 60, 57], ⟨579, true, (28993/250000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨78, false, (156377/250000)⟩, ⟨468, true, (66499/500000)⟩, ⟨689, true, (199469/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨146, true, (37507/125000)⟩, ⟨247, true, (37507/125000)⟩, ⟨48, true, (37647/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨78, false, (156377/250000)⟩, ⟨468, true, (66499/500000)⟩, ⟨689, true, (199469/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨146, true, (37507/125000)⟩, ⟨247, true, (37507/125000)⟩, ⟨13, true, (62679/200000)⟩, ⟨678, true, (24779/250000)⟩, ⟨369, true, (39047/250000)⟩, ⟨589, true, (55607/500000)⟩, ⟨127, true, (26937/250000)⟩, ⟨389, true, (3229/31250)⟩, ⟨38, true, (243/2500)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 10, 11, 15, 17, 22, 25, 26, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 66, 68, 69, 70, 71, 72, 75, 76, 81, 82, 83, 84, 87, 88, 89, 90, 91, 93, 95, 97, 100, 101, 102, 103] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [29, 2, 58, 62, 30, 14], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [28, 40, 61, 62, 63, 5, 6], ⟨467, true, (127471/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [26, 36, 58, 61, 65, 11], ⟨379, true, (139451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 11, 61, 62, 70, 58, 57], ⟨236, true, (60327/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [27, 7, 61, 62, 17, 67], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [25, 49, 56, 1, 70, 12, 65], ⟨16, true, (63871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [24, 46, 17, 12, 28, 27], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 44, 5, 47, 73, 72, 71], ⟨27, true, (119209/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (119209/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨16, true, (63871/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨236, true, (60327/500000)⟩, ⟨379, true, (139451/1000000)⟩, ⟨467, true, (127471/1000000)⟩, ⟨146, false, (659989/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [16, 42], ⟨89, true, (349483/500000)⟩⟩, ⟨.polynomial 28, [4, 3, 55], ⟨13, true, (162659/500000)⟩⟩, ⟨.polynomial 29, [41, 66, 7], ⟨37, false, (606879/1000000)⟩⟩, ⟨.polynomial 30, [73, 69, 13], ⟨48, true, (159499/500000)⟩⟩, ⟨.polynomial 31, [73, 68, 12], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 32, [9, 64, 57], ⟨237, true, (153327/500000)⟩⟩, ⟨.polynomial 33, [59, 11, 49], ⟨139, true, (325451/1000000)⟩⟩, ⟨.polynomial 5, [82, 27, 78, 69, 34], ⟨38, true, (24619/250000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (24619/250000)⟩, ⟨139, true, (325451/1000000)⟩, ⟨237, true, (153327/500000)⟩, ⟨59, true, (75493/250000)⟩, ⟨48, true, (159499/500000)⟩, ⟨37, false, (606879/1000000)⟩, ⟨13, true, (162659/500000)⟩, ⟨89, true, (349483/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [0, 64, 79, 65, 49], ⟨389, true, (103659/1000000)⟩⟩, ⟨.polynomial 11, [5, 27, 8, 59, 43], ⟨489, true, (114639/1000000)⟩⟩, ⟨.polynomial 14, [5, 0, 9, 59, 46], ⟨589, true, (118691/1000000)⟩⟩, ⟨.polynomial 15, [75, 22, 10, 53, 43], ⟨789, true, (36841/250000)⟩⟩, ⟨.polynomial 34, [73, 80, 63, 12, 72, 81, 37], ⟨47, true, (113921/1000000)⟩⟩, ⟨.polynomial 16, [67, 12, 57, 5, 6, 79, 46], ⟨369, true, (163011/1000000)⟩⟩, ⟨.polynomial 35, [56, 12, 78, 68, 79, 67, 37], ⟨67, true, (46993/500000)⟩⟩, ⟨.polynomial 20, [7, 57, 6, 0, 14, 67, 54], ⟨678, true, (49983/500000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (49983/500000)⟩, ⟨67, true, (46993/500000)⟩, ⟨369, true, (163011/1000000)⟩, ⟨47, true, (113921/1000000)⟩, ⟨789, true, (36841/250000)⟩, ⟨589, true, (118691/1000000)⟩, ⟨489, true, (114639/1000000)⟩, ⟨389, true, (103659/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨678, true, (49983/500000)⟩, ⟨67, true, (46993/500000)⟩, ⟨369, true, (163011/1000000)⟩, ⟨47, true, (113921/1000000)⟩, ⟨789, true, (36841/250000)⟩, ⟨589, true, (118691/1000000)⟩, ⟨489, true, (114639/1000000)⟩, ⟨389, true, (103659/1000000)⟩, ⟨38, true, (24619/250000)⟩, ⟨237, true, (153327/500000)⟩, ⟨59, true, (75493/250000)⟩, ⟨48, true, (159499/500000)⟩, ⟨37, false, (606879/1000000)⟩, ⟨13, true, (162659/500000)⟩, ⟨89, true, (349483/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨379, true, (139451/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 39, 40, 43, 47, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 78, 80, 82, 84, 85, 86, 87, 89, 91] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 22, [16, 1, 37], ⟨37, true, (145781/500000)⟩⟩, ⟨.polynomial 36, [2, 47, 31], ⟨69, true, (139993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [14, 39, 3, 18, 16, 9, 6], ⟨689, true, (12651/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [30, 5, 1, 19, 14, 45, 9], ⟨468, true, (34897/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [31, 21, 50, 3, 12, 25], ⟨78, false, (622839/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [31, 39, 53, 8, 15, 40, 38], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [28, 36, 52, 7, 57, 8], ⟨379, true, (14057/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 7, 54, 8, 60, 16, 52], ⟨236, true, (62451/500000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (62451/500000)⟩, ⟨379, true, (14057/100000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨78, false, (622839/1000000)⟩, ⟨468, true, (34897/250000)⟩, ⟨689, true, (12651/62500)⟩, ⟨69, true, (139993/500000)⟩, ⟨37, true, (145781/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [29, 5, 6, 55, 16, 59], ⟨36, true, (105093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [24, 46, 53, 1, 61, 22, 57], ⟨16, true, (129621/1000000)⟩⟩, ⟨.polynomial 27, [10, 40], ⟨89, true, (87477/125000)⟩⟩, ⟨.polynomial 28, [2, 1, 50], ⟨13, true, (163857/500000)⟩⟩, ⟨.polynomial 29, [39, 58, 5], ⟨37, false, (1893/3125)⟩⟩, ⟨.polynomial 30, [63, 60, 9], ⟨48, true, (81397/250000)⟩⟩, ⟨.polynomial 31, [63, 60, 8], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 32, [7, 59, 52], ⟨237, true, (155451/500000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (155451/500000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨48, true, (81397/250000)⟩, ⟨37, false, (1893/3125)⟩, ⟨13, true, (163857/500000)⟩, ⟨89, true, (87477/125000)⟩, ⟨16, true, (129621/1000000)⟩, ⟨36, true, (105093/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 33, [54, 9, 47], ⟨139, true, (32657/100000)⟩⟩, ⟨.polynomial 5, [70, 24, 68, 62, 37], ⟨38, true, (98517/1000000)⟩⟩, ⟨.polynomial 6, [0, 59, 69, 60, 47], ⟨389, true, (10367/100000)⟩⟩, ⟨.polynomial 11, [5, 24, 8, 55, 43], ⟨489, true, (118343/1000000)⟩⟩, ⟨.polynomial 14, [5, 0, 9, 55, 45], ⟨589, true, (60259/500000)⟩⟩, ⟨.polynomial 15, [67, 18, 10, 51, 43], ⟨789, true, (147987/1000000)⟩⟩, ⟨.polynomial 16, [61, 11, 54, 4, 5, 69, 45], ⟨369, true, (163269/1000000)⟩⟩, ⟨.polynomial 35, [53, 11, 69, 62, 21, 61, 41], ⟨67, true, (47221/500000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (47221/500000)⟩, ⟨369, true, (163269/1000000)⟩, ⟨789, true, (147987/1000000)⟩, ⟨589, true, (60259/500000)⟩, ⟨489, true, (118343/1000000)⟩, ⟨389, true, (10367/100000)⟩, ⟨38, true, (98517/1000000)⟩, ⟨139, true, (32657/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [6, 54, 5, 0, 13, 61, 51], ⟨678, true, (50061/500000)⟩⟩, ⟨.polynomial 22, [16, 1, 62], ⟨37, true, (58507/200000)⟩⟩, ⟨.polynomial 36, [2, 72, 56], ⟨69, true, (140221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [14, 64, 3, 18, 16, 8, 5], ⟨689, true, (101441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [55, 5, 1, 19, 14, 70, 8], ⟨468, true, (17677/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [56, 22, 75, 3, 11, 50], ⟨78, false, (310833/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 64, 78, 33, 15, 65, 63], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [53, 61, 77, 7, 82, 8], ⟨379, true, (35153/250000)⟩⟩]
def state10 : List Endpoint := [⟨379, true, (35153/250000)⟩, ⟨579, true, (2979/25000)⟩, ⟨78, false, (310833/500000)⟩, ⟨468, true, (17677/125000)⟩, ⟨689, true, (101441/500000)⟩, ⟨69, true, (140221/500000)⟩, ⟨37, true, (58507/200000)⟩, ⟨678, true, (50061/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨379, true, (35153/250000)⟩, ⟨579, true, (2979/25000)⟩, ⟨78, false, (310833/500000)⟩, ⟨468, true, (17677/125000)⟩, ⟨689, true, (101441/500000)⟩, ⟨69, true, (140221/500000)⟩, ⟨678, true, (50061/500000)⟩, ⟨67, true, (47221/500000)⟩, ⟨589, true, (60259/500000)⟩, ⟨389, true, (10367/100000)⟩, ⟨38, true, (98517/1000000)⟩, ⟨237, true, (155451/500000)⟩, ⟨13, true, (163857/500000)⟩, ⟨47, true, (113921/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 16, 20, 35, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 6, 42, 7, 48, 11, 40], ⟨236, true, (125597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [19, 5, 6, 43, 11, 47], ⟨36, true, (105157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [16, 35, 41, 1, 49, 14, 45], ⟨16, true, (129999/1000000)⟩⟩, ⟨.polynomial 27, [9, 29], ⟨89, true, (174993/250000)⟩⟩, ⟨.polynomial 28, [2, 1, 39], ⟨13, true, (82039/250000)⟩⟩, ⟨.polynomial 29, [29, 46, 5], ⟨37, false, (302859/500000)⟩⟩, ⟨.polynomial 30, [51, 48, 9], ⟨48, true, (40927/125000)⟩⟩, ⟨.polynomial 31, [51, 48, 8], ⟨59, true, (7629/25000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (7629/25000)⟩, ⟨48, true, (40927/125000)⟩, ⟨37, false, (302859/500000)⟩, ⟨13, true, (82039/250000)⟩, ⟨89, true, (174993/250000)⟩, ⟨16, true, (129999/1000000)⟩, ⟨36, true, (105157/1000000)⟩, ⟨236, true, (125597/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [7, 47, 41], ⟨237, true, (311597/1000000)⟩⟩, ⟨.polynomial 33, [43, 9, 36], ⟨139, true, (81653/250000)⟩⟩, ⟨.polynomial 5, [58, 19, 56, 50, 27], ⟨38, true, (49259/500000)⟩⟩, ⟨.polynomial 11, [4, 19, 7, 43, 32], ⟨489, true, (119289/1000000)⟩⟩, ⟨.polynomial 14, [4, 0, 8, 43, 34], ⟨589, true, (120929/1000000)⟩⟩, ⟨.polynomial 15, [54, 17, 9, 39, 32], ⟨789, true, (148089/1000000)⟩⟩, ⟨.polynomial 16, [49, 10, 42, 3, 4, 56, 34], ⟨369, true, (81647/500000)⟩⟩, ⟨.polynomial 35, [41, 10, 56, 50, 20, 49, 30], ⟨67, true, (94563/1000000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (94563/1000000)⟩, ⟨369, true, (81647/500000)⟩, ⟨789, true, (148089/1000000)⟩, ⟨589, true, (120929/1000000)⟩, ⟨489, true, (119289/1000000)⟩, ⟨38, true, (49259/500000)⟩, ⟨139, true, (81653/250000)⟩, ⟨237, true, (311597/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [5, 42, 25, 0, 12, 49, 40], ⟨678, true, (50077/500000)⟩⟩, ⟨.polynomial 22, [15, 1, 50], ⟨37, true, (3659/12500)⟩⟩, ⟨.polynomial 36, [2, 59, 44], ⟨69, true, (280563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [13, 52, 3, 17, 15, 28, 5], ⟨689, true, (40587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [44, 5, 1, 18, 13, 57, 8], ⟨468, true, (141899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [45, 21, 62, 3, 10, 39], ⟨78, false, (310811/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 52, 65, 35, 14, 53, 51], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [42, 49, 64, 7, 69, 8], ⟨379, true, (17577/125000)⟩⟩]
def state13 : List Endpoint := [⟨379, true, (17577/125000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨78, false, (310811/500000)⟩, ⟨468, true, (141899/1000000)⟩, ⟨689, true, (40587/200000)⟩, ⟨69, true, (280563/1000000)⟩, ⟨37, true, (3659/12500)⟩, ⟨678, true, (50077/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 7, 66, 8, 72, 15, 64], ⟨236, true, (125703/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [43, 5, 6, 67, 14, 71], ⟨36, true, (105171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [40, 59, 65, 1, 73, 21, 69], ⟨16, true, (130069/1000000)⟩⟩, ⟨.polynomial 27, [10, 53], ⟨89, true, (175001/250000)⟩⟩, ⟨.polynomial 28, [2, 1, 63], ⟨13, true, (4103/12500)⟩⟩, ⟨.polynomial 29, [53, 70, 5], ⟨37, false, (302857/500000)⟩⟩, ⟨.polynomial 30, [75, 72, 9], ⟨48, true, (327899/1000000)⟩⟩, ⟨.polynomial 31, [75, 72, 8], ⟨59, true, (305203/1000000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (305203/1000000)⟩, ⟨48, true, (327899/1000000)⟩, ⟨37, false, (302857/500000)⟩, ⟨13, true, (4103/12500)⟩, ⟨89, true, (175001/250000)⟩, ⟨16, true, (130069/1000000)⟩, ⟨36, true, (105171/1000000)⟩, ⟨236, true, (125703/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨59, true, (305203/1000000)⟩, ⟨48, true, (327899/1000000)⟩, ⟨37, false, (302857/500000)⟩, ⟨13, true, (4103/12500)⟩, ⟨89, true, (175001/250000)⟩, ⟨36, true, (105171/1000000)⟩, ⟨236, true, (125703/1000000)⟩, ⟨379, true, (17577/125000)⟩, ⟨689, true, (40587/200000)⟩, ⟨69, true, (280563/1000000)⟩, ⟨589, true, (120929/1000000)⟩, ⟨38, true, (49259/500000)⟩, ⟨389, true, (10367/100000)⟩, ⟨47, true, (113921/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 19, 21, 41, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [6, 38, 32], ⟨237, true, (311703/1000000)⟩⟩, ⟨.polynomial 33, [34, 8, 27], ⟨139, true, (40827/125000)⟩⟩, ⟨.polynomial 11, [3, 12, 6, 33, 22], ⟨489, true, (119513/1000000)⟩⟩, ⟨.polynomial 14, [3, 0, 7, 33, 24], ⟨589, true, (6051/50000)⟩⟩, ⟨.polynomial 15, [44, 12, 8, 29, 22], ⟨789, true, (148103/1000000)⟩⟩, ⟨.polynomial 16, [39, 9, 32, 16, 3, 46, 24], ⟨369, true, (81649/500000)⟩⟩, ⟨.polynomial 35, [31, 9, 46, 40, 15, 39, 21], ⟨67, true, (9459/100000)⟩⟩, ⟨.polynomial 20, [18, 32, 19, 0, 11, 39, 30], ⟨678, true, (100161/1000000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (100161/1000000)⟩, ⟨67, true, (9459/100000)⟩, ⟨369, true, (81649/500000)⟩, ⟨789, true, (148103/1000000)⟩, ⟨589, true, (6051/50000)⟩, ⟨489, true, (119513/1000000)⟩, ⟨139, true, (40827/125000)⟩, ⟨237, true, (311703/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [13, 1, 40], ⟨37, true, (292761/1000000)⟩⟩, ⟨.polynomial 36, [2, 49, 34], ⟨69, true, (28059/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [12, 42, 3, 15, 14, 22, 5], ⟨689, true, (3171/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [34, 5, 1, 16, 12, 47, 8], ⟨468, true, (142023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [35, 19, 52, 3, 23, 29], ⟨78, false, (310809/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [35, 42, 55, 26, 13, 43, 41], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [32, 39, 54, 7, 59, 8], ⟨379, true, (140617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 7, 56, 8, 62, 14, 54], ⟨236, true, (3143/25000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (3143/25000)⟩, ⟨379, true, (140617/1000000)⟩, ⟨579, true, (14901/125000)⟩, ⟨78, false, (310809/500000)⟩, ⟨468, true, (142023/1000000)⟩, ⟨689, true, (3171/15625)⟩, ⟨69, true, (28059/100000)⟩, ⟨37, true, (292761/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [33, 5, 6, 57, 27, 61], ⟨36, true, (52587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [31, 49, 55, 1, 63, 20, 59], ⟨16, true, (65041/500000)⟩⟩, ⟨.polynomial 27, [10, 43], ⟨89, true, (700011/1000000)⟩⟩, ⟨.polynomial 28, [2, 1, 53], ⟨13, true, (5129/15625)⟩⟩, ⟨.polynomial 29, [43, 60, 5], ⟨37, false, (605713/1000000)⟩⟩, ⟨.polynomial 30, [65, 62, 9], ⟨48, true, (328023/1000000)⟩⟩, ⟨.polynomial 31, [65, 62, 8], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 32, [7, 61, 55], ⟨237, true, (7793/25000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (7793/25000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (328023/1000000)⟩, ⟨37, false, (605713/1000000)⟩, ⟨13, true, (5129/15625)⟩, ⟨89, true, (700011/1000000)⟩, ⟨16, true, (65041/500000)⟩, ⟨36, true, (52587/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [57, 9, 50], ⟨139, true, (326617/1000000)⟩⟩, ⟨.polynomial 11, [3, 21, 6, 56, 45], ⟨489, true, (23913/200000)⟩⟩, ⟨.polynomial 14, [3, 0, 7, 56, 47], ⟨589, true, (1513/12500)⟩⟩, ⟨.polynomial 15, [67, 16, 8, 52, 45], ⟨789, true, (74053/500000)⟩⟩, ⟨.polynomial 16, [62, 9, 55, 39, 3, 69, 47], ⟨369, true, (163299/1000000)⟩⟩, ⟨.polynomial 35, [54, 9, 69, 63, 19, 62, 44], ⟨67, true, (23649/250000)⟩⟩, ⟨.polynomial 20, [41, 55, 42, 0, 11, 62, 53], ⟨678, true, (100163/1000000)⟩⟩, ⟨.polynomial 22, [14, 1, 63], ⟨37, true, (29277/100000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (29277/100000)⟩, ⟨678, true, (100163/1000000)⟩, ⟨67, true, (23649/250000)⟩, ⟨369, true, (163299/1000000)⟩, ⟨789, true, (74053/500000)⟩, ⟨589, true, (1513/12500)⟩, ⟨489, true, (23913/200000)⟩, ⟨139, true, (326617/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [2, 72, 57], ⟨69, true, (70149/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [12, 65, 3, 16, 14, 45, 5], ⟨689, true, (101473/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [57, 5, 1, 17, 12, 70, 8], ⟨468, true, (71027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [58, 20, 75, 3, 46, 52], ⟨78, false, (621617/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 65, 78, 49, 13, 66, 64], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 6, 78, 7, 84, 13, 76], ⟨236, true, (62861/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [55, 4, 5, 79, 49, 83], ⟨36, true, (4207/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [53, 71, 77, 1, 85, 19, 81], ⟨16, true, (26017/200000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (26017/200000)⟩, ⟨36, true, (4207/40000)⟩, ⟨236, true, (62861/500000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨78, false, (621617/1000000)⟩, ⟨468, true, (71027/500000)⟩, ⟨689, true, (101473/500000)⟩, ⟨69, true, (70149/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨16, true, (26017/200000)⟩, ⟨36, true, (4207/40000)⟩, ⟨236, true, (62861/500000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨468, true, (71027/500000)⟩, ⟨689, true, (101473/500000)⟩, ⟨69, true, (70149/250000)⟩, ⟨678, true, (100163/1000000)⟩, ⟨589, true, (1513/12500)⟩, ⟨139, true, (326617/1000000)⟩, ⟨37, false, (605713/1000000)⟩, ⟨38, true, (49259/500000)⟩, ⟨389, true, (10367/100000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 7, 9, 13, 15, 19, 51, 52, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [7, 22], ⟨89, true, (700013/1000000)⟩⟩, ⟨.polynomial 28, [2, 1, 30], ⟨13, true, (16413/50000)⟩⟩, ⟨.polynomial 30, [39, 37, 6], ⟨48, true, (164027/500000)⟩⟩, ⟨.polynomial 31, [39, 37, 6], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 32, [6, 37, 31], ⟨237, true, (155861/500000)⟩⟩, ⟨.polynomial 11, [2, 13, 4, 31, 23], ⟨489, true, (119577/1000000)⟩⟩, ⟨.polynomial 14, [2, 0, 5, 31, 25], ⟨589, true, (24209/200000)⟩⟩, ⟨.polynomial 15, [41, 12, 6, 29, 23], ⟨789, true, (148107/1000000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (148107/1000000)⟩, ⟨589, true, (24209/200000)⟩, ⟨489, true, (119577/1000000)⟩, ⟨237, true, (155861/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨48, true, (164027/500000)⟩, ⟨13, true, (16413/50000)⟩, ⟨89, true, (700013/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [37, 7, 31, 19, 17, 43, 25], ⟨369, true, (1633/10000)⟩⟩, ⟨.polynomial 35, [31, 7, 43, 38, 15, 37, 22], ⟨67, true, (94597/1000000)⟩⟩, ⟨.polynomial 36, [0, 44, 32], ⟨69, true, (280597/1000000)⟩⟩, ⟨.polynomial 37, [13, 43, 2], ⟨239, true, (191011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [22, 39, 2, 13, 11, 24, 4], ⟨689, true, (202947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [33, 4, 2, 14, 10, 44, 7], ⟨468, true, (71031/500000)⟩⟩, ⟨.polynomial 30, [51, 49, 0], ⟨48, true, (164031/500000)⟩⟩, ⟨.polynomial 11, [0, 8, 14, 41, 33], ⟨489, true, (5979/50000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (5979/50000)⟩, ⟨48, true, (164031/500000)⟩, ⟨468, true, (71031/500000)⟩, ⟨689, true, (202947/1000000)⟩, ⟨239, true, (191011/500000)⟩, ⟨69, true, (280597/1000000)⟩, ⟨67, true, (94597/1000000)⟩, ⟨369, true, (1633/10000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [38, 14, 50, 45, 5, 44, 29], ⟨67, true, (47299/500000)⟩⟩, ⟨.polynomial 36, [0, 51, 39], ⟨69, true, (140299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [38, 9, 0, 19, 3, 49, 2], ⟨468, true, (8879/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,5, true⟩, [34, 6, 1, 54, 40, 49, 33], ⟨356, false, (553019/1000000)⟩⟩, ⟨.polynomial 30, [57, 55, 1], ⟨48, true, (5126/15625)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (5126/15625)⟩, ⟨356, false, (553019/1000000)⟩, ⟨468, true, (8879/62500)⟩, ⟨69, true, (140299/500000)⟩, ⟨67, true, (47299/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-5126/15625),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-700013/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-191011/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-62861/500000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-155861/500000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-140299/500000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation15
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation15
def factor15 : Polynomial := [((553019/1000000),[4, 13]), ((29681/40000),[2, 13]), ((-553019/1000000),[12]), ((-29681/40000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (5126/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((5126/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (700013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((700013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (191011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((191011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (62861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((62861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (155861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((155861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (140299/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((140299/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (553019/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((553019/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor15
    norm_num [CoordinateRelation15.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(239317/500000)), ((717351/1000000),(220/251)), ((90507/200000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((34121/100000),(110777/200000)), ((43301/200000),(106757/250000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(109493/200000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(494473/1000000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((43301/200000),(161721/250000)), ((31/251),(134121/250000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((798651/1000000),1), ((31/251),(548431/1000000)), ((31/251),(528279/1000000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(355343/500000)⟩, ⟨0,13,true,(52137/62500)⟩, ⟨1,3,true,(55451/125000)⟩, ⟨1,11,false,(548431/1000000)⟩, ⟨2,10,true,(798651/1000000)⟩, ⟨3,12,false,(528279/1000000)⟩, ⟨4,1,false,(494473/1000000)⟩, ⟨5,3,true,(111239/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(239317/500000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((60551/250000),(301713/500000)), ((43301/200000),(134121/250000)), ((31/251),(264813/500000)), ((20699/50000),(156699/200000)), ((857557/1000000),1), ((31/251),(548431/1000000)), ((31/251),(528279/1000000)), ((52137/62500),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(857557/1000000)⟩, ⟨6,7,true,(41741/250000)⟩, ⟨7,6,false,(301713/500000)⟩, ⟨8,1,false,(239317/500000)⟩, ⟨8,9,true,(20699/50000)⟩, ⟨9,6,true,(60551/250000)⟩, ⟨10,8,false,(264813/500000)⟩, ⟨11,7,true,(43301/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(239317/500000)), ((717351/1000000),(220/251)), ((90507/200000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((302339/1000000),(301713/500000)), ((43301/200000),(106757/250000)), ((31/251),(264813/500000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(548431/1000000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(138301/500000)⟩, ⟨13,9,true,(115879/250000)⟩, ⟨14,6,true,(302339/1000000)⟩, ⟨15,7,false,(106757/250000)⟩, ⟨0,2,true,(717351/1000000)⟩, ⟨0,13,true,(840857/1000000)⟩, ⟨1,3,true,(224227/500000)⟩, ⟨5,3,true,(90507/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨5,10,true,(863283/1000000)⟩, ⟨5,11,false,(109493/200000)⟩, ⟨7,6,false,(110777/200000)⟩, ⟨10,8,false,(213557/500000)⟩, ⟨16,8,true,(30803/200000)⟩, ⟨14,6,true,(34121/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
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
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  exact coordinate_bounds p hbox hs hstate22


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3336601590937/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10595090465829/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1242464547/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-220752961/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1893845896811/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22173806885759/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4068427/48828125))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-178988323/1250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-748981583/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-185268456577/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4243169109927/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3404591696811/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-23727859611/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((81638190166419/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb19 := (Bracket.fact (2,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨369, false, (23086665253729/50200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (13435629/25100000)⟩, ⟨125, false, (26062125577/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨68, false, (19046007/62750000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10531965033/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (4214053069/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (13123803589297/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (115977501/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5438374423/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (23086665253729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((23086665253729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,6) true (13435629/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((13435629/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26062125577/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26062125577/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (19046007/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((19046007/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10531965033/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10531965033/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (4214053069/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((4214053069/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((88892181/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (138765501/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138765501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (13123803589297/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-13123803589297/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (115977501/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-115977501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (5438374423/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5438374423/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (6428541543771107/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6428541543771107/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (3931747833/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3931747833/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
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
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (0,6,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,4,5,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 50, 33], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [70, 60, 69, 61, 11], ⟨36, true, (26529/250000)⟩⟩, ⟨.polynomial 2, [55, 51, 54, 52, 1], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 3, [72, 48, 71, 49, 27], ⟨389, true, (110389/1000000)⟩⟩, ⟨.polynomial 4, [74, 46, 2, 48, 26], ⟨356, true, (88767/500000)⟩⟩, ⟨.polynomial 5, [3, 45, 73, 47, 27], ⟨369, true, (142651/1000000)⟩⟩, ⟨.polynomial 6, [50, 44, 49, 48, 10], ⟨138, true, (112209/1000000)⟩⟩, ⟨.polynomial 7, [60, 36, 4, 40, 8], ⟨127, true, (14091/125000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (14091/125000)⟩, ⟨138, true, (112209/1000000)⟩, ⟨369, true, (142651/1000000)⟩, ⟨356, true, (88767/500000)⟩, ⟨389, true, (110389/1000000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨36, true, (26529/250000)⟩, ⟨247, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 36, 67, 50, 10], ⟨16, true, (30199/250000)⟩⟩, ⟨.polynomial 9, [74, 39, 66, 44, 24], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [78, 36, 68, 4, 21], ⟨379, true, (41039/250000)⟩⟩, ⟨.polynomial 11, [70, 7, 68, 5, 31], ⟨689, true, (155729/1000000)⟩⟩, ⟨.polynomial 12, [75, 2, 69, 46, 29], ⟨589, true, (27919/250000)⟩⟩, ⟨.polynomial 13, [71, 1, 70, 39, 24], ⟨789, true, (83361/500000)⟩⟩, ⟨.polynomial 14, [56, 71, 42, 83, 54, 74, 27], ⟨369, true, (7899/50000)⟩⟩, ⟨.polynomial 15, [82, 7, 51, 87, 79, 68, 20], ⟨47, true, (56063/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (56063/500000)⟩, ⟨369, true, (7899/50000)⟩, ⟨789, true, (83361/500000)⟩, ⟨589, true, (27919/250000)⟩, ⟨689, true, (155729/1000000)⟩, ⟨379, true, (41039/250000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨16, true, (30199/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 9, 76, 63, 81, 58, 38], ⟨468, true, (24047/200000)⟩⟩, ⟨.polynomial 17, [69, 58, 66, 64, 68, 59, 26], ⟨467, true, (14691/125000)⟩⟩, ⟨.polynomial 18, [87, 44, 14, 79, 75, 57, 38], ⟨678, true, (50569/500000)⟩⟩, ⟨.polynomial 19, [17, 10, 61], ⟨13, true, (39989/125000)⟩⟩, ⟨.polynomial 20, [40, 78, 9], ⟨37, false, (144083/250000)⟩⟩, ⟨.polynomial 21, [87, 81, 4], ⟨48, true, (61247/200000)⟩⟩, ⟨.polynomial 22, [55, 4, 51], ⟨146, true, (37941/125000)⟩⟩, ⟨.polynomial 23, [82, 37], ⟨56, true, (49501/500000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (49501/500000)⟩, ⟨146, true, (37941/125000)⟩, ⟨48, true, (61247/200000)⟩, ⟨37, false, (144083/250000)⟩, ⟨13, true, (39989/125000)⟩, ⟨678, true, (50569/500000)⟩, ⟨467, true, (14691/125000)⟩, ⟨468, true, (24047/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 19, 0, 22, 2, 70, 59], ⟨468, true, (13619/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 67, 16, 23, 92, 73, 62], ⟨456, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [5, 65, 87, 24, 83, 22, 12], ⟨689, true, (42987/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 60, 89, 11, 90, 61, 58], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [46, 3, 88, 94, 47, 28], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 61, 91, 93, 95, 3, 6], ⟨467, true, (3199/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [41, 56, 88, 91, 51, 50], ⟨37, false, (572037/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [42, 57, 89, 92, 43, 41], ⟨78, false, (5921/10000)⟩⟩]
def state3 : List Endpoint := [⟨78, false, (5921/10000)⟩, ⟨37, false, (572037/1000000)⟩, ⟨467, true, (3199/25000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨689, true, (42987/200000)⟩, ⟨456, true, (65287/500000)⟩, ⟨468, true, (13619/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨78, false, (5921/10000)⟩, ⟨37, false, (572037/1000000)⟩, ⟨467, true, (3199/25000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨689, true, (42987/200000)⟩, ⟨468, true, (13619/100000)⟩, ⟨13, true, (39989/125000)⟩, ⟨678, true, (50569/500000)⟩, ⟨369, true, (7899/50000)⟩, ⟨589, true, (27919/250000)⟩, ⟨389, true, (110389/1000000)⟩, ⟨36, true, (26529/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (13435629/25100000)⟩, ⟨125, false, (26062125577/31500500000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10531965033/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (5438374423/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 12, 13, 17, 19, 28, 30, 35, 36, 37, 39, 40, 42, 43, 45, 47, 49, 51, 52, 57, 58, 59, 60, 61, 63, 65, 66, 67, 69, 71, 73, 74, 78, 81, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [19, 26, 44, 47, 51, 9], ⟨379, true, (167163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 9, 47, 48, 57, 44, 43], ⟨236, true, (61107/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [19, 37, 41, 0, 56, 9, 50], ⟨16, true, (128769/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 32, 5, 34, 58, 57, 56], ⟨27, true, (119209/1000000)⟩⟩, ⟨.polynomial 24, [12, 30], ⟨89, true, (175247/250000)⟩⟩, ⟨.polynomial 25, [17, 2, 42], ⟨13, true, (65577/200000)⟩⟩, ⟨.polynomial 26, [56, 52, 12], ⟨48, true, (32219/100000)⟩⟩, ⟨.polynomial 27, [56, 51, 11], ⟨59, true, (75493/250000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (75493/250000)⟩, ⟨48, true, (32219/100000)⟩, ⟨13, true, (65577/200000)⟩, ⟨89, true, (175247/250000)⟩, ⟨27, true, (119209/1000000)⟩, ⟨16, true, (128769/1000000)⟩, ⟨236, true, (61107/500000)⟩, ⟨379, true, (167163/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [6, 47, 43], ⟨237, true, (154107/500000)⟩⟩, ⟨.polynomial 29, [45, 8, 36], ⟨139, true, (353163/1000000)⟩⟩, ⟨.polynomial 9, [3, 20, 5, 43, 31], ⟨489, true, (28857/250000)⟩⟩, ⟨.polynomial 12, [3, 0, 6, 43, 33], ⟨589, true, (23939/200000)⟩⟩, ⟨.polynomial 13, [56, 17, 7, 38, 31], ⟨789, true, (179709/1000000)⟩⟩, ⟨.polynomial 30, [54, 61, 47, 9, 53, 62, 28], ⟨47, true, (115211/1000000)⟩⟩, ⟨.polynomial 14, [51, 9, 42, 66, 4, 60, 34], ⟨369, true, (168003/1000000)⟩⟩, ⟨.polynomial 31, [41, 9, 59, 52, 60, 51, 28], ⟨67, true, (23583/250000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (23583/250000)⟩, ⟨369, true, (168003/1000000)⟩, ⟨47, true, (115211/1000000)⟩, ⟨789, true, (179709/1000000)⟩, ⟨589, true, (23939/200000)⟩, ⟨489, true, (28857/250000)⟩, ⟨139, true, (353163/1000000)⟩, ⟨237, true, (154107/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 18, [68, 42, 27, 0, 11, 51, 40], ⟨678, true, (51047/500000)⟩⟩, ⟨.polynomial 32, [29, 1, 52], ⟨37, true, (36681/125000)⟩⟩, ⟨.polynomial 33, [2, 62, 44], ⟨69, true, (70083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [20, 54, 3, 31, 14, 30, 6], ⟨689, true, (43853/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [44, 5, 1, 32, 13, 58, 9], ⟨468, true, (35513/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [45, 20, 65, 3, 73, 39], ⟨78, false, (295761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [46, 21, 66, 4, 47, 38], ⟨237, false, (588981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 54, 71, 9, 15, 55, 53], ⟨579, true, (118809/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (118809/1000000)⟩, ⟨237, false, (588981/1000000)⟩, ⟨78, false, (295761/500000)⟩, ⟨468, true, (35513/250000)⟩, ⟨689, true, (43853/200000)⟩, ⟨69, true, (70083/250000)⟩, ⟨37, true, (36681/125000)⟩, ⟨678, true, (51047/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨579, true, (118809/1000000)⟩, ⟨237, false, (588981/1000000)⟩, ⟨78, false, (295761/500000)⟩, ⟨468, true, (35513/250000)⟩, ⟨689, true, (43853/200000)⟩, ⟨69, true, (70083/250000)⟩, ⟨678, true, (51047/500000)⟩, ⟨67, true, (23583/250000)⟩, ⟨369, true, (168003/1000000)⟩, ⟨47, true, (115211/1000000)⟩, ⟨589, true, (23939/200000)⟩, ⟨489, true, (28857/250000)⟩, ⟨237, true, (154107/500000)⟩, ⟨48, true, (32219/100000)⟩, ⟨13, true, (65577/200000)⟩, ⟨389, true, (110389/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (13435629/25100000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10531965033/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 17, 18, 35, 37, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 66, 68, 70, 72, 73, 74, 75, 76, 78, 80] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [20, 27, 40, 7, 45, 8], ⟨379, true, (16913/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [21, 28, 41, 8, 14, 4, 12], ⟨478, true, (161219/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 8, 43, 9, 50, 14, 41], ⟨236, true, (31709/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [22, 7, 8, 44, 49, 48], ⟨36, true, (106271/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 38, 42, 1, 51, 18, 46], ⟨16, true, (16261/125000)⟩⟩, ⟨.polynomial 24, [11, 32], ⟨89, true, (87743/125000)⟩⟩, ⟨.polynomial 25, [2, 1, 42], ⟨13, true, (329359/1000000)⟩⟩, ⟨.polynomial 34, [32, 47, 6], ⟨37, false, (285679/500000)⟩⟩]
def state7 : List Endpoint := [⟨37, false, (285679/500000)⟩, ⟨13, true, (329359/1000000)⟩, ⟨89, true, (87743/125000)⟩, ⟨16, true, (16261/125000)⟩, ⟨36, true, (106271/1000000)⟩, ⟨236, true, (31709/250000)⟩, ⟨478, true, (161219/1000000)⟩, ⟨379, true, (16913/100000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 26, [52, 49, 11], ⟨48, true, (82013/250000)⟩⟩, ⟨.polynomial 27, [52, 49, 9], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 28, [7, 48, 44], ⟨237, true, (78209/250000)⟩⟩, ⟨.polynomial 29, [46, 10, 39], ⟨139, true, (35513/100000)⟩⟩, ⟨.polynomial 9, [3, 22, 6, 45, 34], ⟨489, true, (59639/500000)⟩⟩, ⟨.polynomial 12, [3, 0, 7, 45, 36], ⟨589, true, (121597/1000000)⟩⟩, ⟨.polynomial 13, [54, 18, 8, 41, 34], ⟨789, true, (90373/500000)⟩⟩, ⟨.polynomial 14, [51, 9, 44, 61, 3, 56, 36], ⟨369, true, (42091/250000)⟩⟩]
def state8 : List Endpoint := [⟨369, true, (42091/250000)⟩, ⟨789, true, (90373/500000)⟩, ⟨589, true, (121597/1000000)⟩, ⟨489, true, (59639/500000)⟩, ⟨139, true, (35513/100000)⟩, ⟨237, true, (78209/250000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨48, true, (82013/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 31, [43, 9, 56, 52, 21, 51, 32], ⟨67, true, (9471/100000)⟩⟩, ⟨.polynomial 18, [63, 44, 32, 0, 11, 51, 42], ⟨678, true, (102251/1000000)⟩⟩, ⟨.polynomial 32, [14, 1, 52], ⟨37, true, (293981/1000000)⟩⟩, ⟨.polynomial 33, [2, 59, 46], ⟨69, true, (28071/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 54, 3, 16, 11, 57, 18], ⟨468, true, (143947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [13, 55, 4, 17, 15, 36, 6], ⟨689, true, (109881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [47, 21, 62, 3, 68, 41], ⟨78, false, (294727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [48, 22, 63, 4, 49, 41], ⟨237, false, (588039/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, false, (588039/1000000)⟩, ⟨78, false, (294727/500000)⟩, ⟨689, true, (109881/500000)⟩, ⟨468, true, (143947/1000000)⟩, ⟨69, true, (28071/100000)⟩, ⟨37, true, (293981/1000000)⟩, ⟨678, true, (102251/1000000)⟩, ⟨67, true, (9471/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 55, 66, 33, 14, 56, 54], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [45, 52, 65, 8, 70, 9], ⟨379, true, (169201/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [46, 53, 66, 9, 17, 5, 13], ⟨478, true, (4127/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 9, 68, 10, 75, 16, 66], ⟨236, true, (31921/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [47, 6, 8, 69, 74, 73], ⟨36, true, (21263/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 63, 67, 1, 76, 22, 71], ⟨16, true, (6519/50000)⟩⟩, ⟨.polynomial 24, [12, 57], ⟨89, true, (702101/1000000)⟩⟩, ⟨.polynomial 25, [2, 1, 67], ⟨13, true, (65939/200000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (65939/200000)⟩, ⟨89, true, (702101/1000000)⟩, ⟨16, true, (6519/50000)⟩, ⟨36, true, (21263/200000)⟩, ⟨236, true, (31921/250000)⟩, ⟨478, true, (4127/25000)⟩, ⟨379, true, (169201/1000000)⟩, ⟨579, true, (2979/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨13, true, (65939/200000)⟩, ⟨89, true, (702101/1000000)⟩, ⟨36, true, (21263/200000)⟩, ⟨236, true, (31921/250000)⟩, ⟨478, true, (4127/25000)⟩, ⟨379, true, (169201/1000000)⟩, ⟨579, true, (2979/25000)⟩, ⟨689, true, (109881/500000)⟩, ⟨468, true, (143947/1000000)⟩, ⟨69, true, (28071/100000)⟩, ⟨589, true, (121597/1000000)⟩, ⟨47, true, (115211/1000000)⟩, ⟨389, true, (110389/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (13435629/25100000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10531965033/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 18, 41, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [22, 37, 5], ⟨37, false, (571287/1000000)⟩⟩, ⟨.polynomial 26, [42, 39, 9], ⟨48, true, (329947/1000000)⟩⟩, ⟨.polynomial 27, [42, 39, 8], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 28, [6, 38, 34], ⟨237, true, (78421/250000)⟩⟩, ⟨.polynomial 29, [36, 9, 29], ⟨139, true, (355201/1000000)⟩⟩, ⟨.polynomial 9, [3, 15, 6, 35, 24], ⟨489, true, (12027/100000)⟩⟩, ⟨.polynomial 12, [3, 0, 7, 35, 26], ⟨589, true, (61013/500000)⟩⟩, ⟨.polynomial 13, [44, 14, 8, 31, 24], ⟨789, true, (1447/8000)⟩⟩]
def state11 : List Endpoint := [⟨789, true, (1447/8000)⟩, ⟨589, true, (61013/500000)⟩, ⟨489, true, (12027/100000)⟩, ⟨139, true, (355201/1000000)⟩, ⟨237, true, (78421/250000)⟩, ⟨59, true, (7629/25000)⟩, ⟨48, true, (329947/1000000)⟩, ⟨37, false, (571287/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [41, 9, 34, 51, 3, 46, 26], ⟨369, true, (21049/125000)⟩⟩, ⟨.polynomial 31, [33, 9, 46, 42, 18, 41, 22], ⟨67, true, (47403/500000)⟩⟩, ⟨.polynomial 18, [53, 34, 22, 0, 11, 41, 32], ⟨678, true, (102281/1000000)⟩⟩, ⟨.polynomial 32, [13, 1, 42], ⟨37, true, (294121/1000000)⟩⟩, ⟨.polynomial 33, [2, 49, 36], ⟨69, true, (140403/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 44, 3, 15, 11, 47, 17], ⟨468, true, (72493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [13, 45, 4, 16, 15, 26, 6], ⟨689, true, (219831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [37, 20, 52, 3, 58, 31], ⟨78, false, (589379/1000000)⟩⟩]
def state12 : List Endpoint := [⟨78, false, (589379/1000000)⟩, ⟨689, true, (219831/1000000)⟩, ⟨468, true, (72493/500000)⟩, ⟨69, true, (140403/500000)⟩, ⟨37, true, (294121/1000000)⟩, ⟨678, true, (102281/1000000)⟩, ⟨67, true, (47403/500000)⟩, ⟨369, true, (21049/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [38, 21, 53, 4, 39, 31], ⟨237, false, (117601/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 45, 56, 28, 14, 46, 44], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [35, 42, 55, 8, 60, 9], ⟨379, true, (84603/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [36, 43, 56, 9, 17, 5, 13], ⟨478, true, (166259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 9, 58, 10, 65, 16, 56], ⟨236, true, (63911/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [37, 6, 8, 59, 64, 63], ⟨36, true, (106327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 53, 57, 1, 66, 22, 61], ⟨16, true, (32609/250000)⟩⟩, ⟨.polynomial 24, [12, 47], ⟨89, true, (702131/1000000)⟩⟩]
def state13 : List Endpoint := [⟨89, true, (702131/1000000)⟩, ⟨16, true, (32609/250000)⟩, ⟨36, true, (106327/1000000)⟩, ⟨236, true, (63911/500000)⟩, ⟨478, true, (166259/1000000)⟩, ⟨379, true, (84603/500000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨237, false, (117601/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [2, 1, 57], ⟨13, true, (329763/1000000)⟩⟩, ⟨.polynomial 34, [47, 62, 6], ⟨37, false, (285641/500000)⟩⟩, ⟨.polynomial 26, [67, 64, 12], ⟨48, true, (165493/500000)⟩⟩, ⟨.polynomial 27, [67, 64, 9], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 28, [7, 63, 59], ⟨237, true, (156911/500000)⟩⟩, ⟨.polynomial 29, [61, 10, 54], ⟨139, true, (177603/500000)⟩⟩, ⟨.polynomial 9, [3, 23, 6, 60, 49], ⟨489, true, (120579/1000000)⟩⟩, ⟨.polynomial 12, [3, 0, 7, 60, 51], ⟨589, true, (122149/1000000)⟩⟩]
def state14 : List Endpoint := [⟨589, true, (122149/1000000)⟩, ⟨489, true, (120579/1000000)⟩, ⟨139, true, (177603/500000)⟩, ⟨237, true, (156911/500000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (165493/500000)⟩, ⟨37, false, (285641/500000)⟩, ⟨13, true, (329763/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [69, 17, 8, 56, 49], ⟨789, true, (90447/500000)⟩⟩, ⟨.polynomial 14, [66, 9, 59, 76, 3, 71, 51], ⟨369, true, (168397/1000000)⟩⟩, ⟨.polynomial 31, [58, 9, 71, 67, 21, 66, 47], ⟨67, true, (23707/250000)⟩⟩, ⟨.polynomial 18, [78, 59, 47, 0, 11, 66, 57], ⟨678, true, (102287/1000000)⟩⟩, ⟨.polynomial 32, [14, 1, 67], ⟨37, true, (58831/200000)⟩⟩, ⟨.polynomial 33, [2, 74, 61], ⟨69, true, (70207/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 69, 3, 16, 11, 72, 18], ⟨468, true, (145377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [13, 70, 4, 17, 15, 51, 6], ⟨689, true, (109921/500000)⟩⟩]
def state15 : List Endpoint := [⟨689, true, (109921/500000)⟩, ⟨468, true, (145377/1000000)⟩, ⟨69, true, (70207/250000)⟩, ⟨37, true, (58831/200000)⟩, ⟨678, true, (102287/1000000)⟩, ⟨67, true, (23707/250000)⟩, ⟨369, true, (168397/1000000)⟩, ⟨789, true, (90447/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨689, true, (109921/500000)⟩, ⟨468, true, (145377/1000000)⟩, ⟨69, true, (70207/250000)⟩, ⟨37, true, (58831/200000)⟩, ⟨678, true, (102287/1000000)⟩, ⟨67, true, (23707/250000)⟩, ⟨369, true, (168397/1000000)⟩, ⟨589, true, (122149/1000000)⟩, ⟨489, true, (120579/1000000)⟩, ⟨237, true, (156911/500000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (165493/500000)⟩, ⟨13, true, (329763/1000000)⟩, ⟨379, true, (84603/500000)⟩, ⟨47, true, (115211/1000000)⟩, ⟨389, true, (110389/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (13435629/25100000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10531965033/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 21, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [24, 13, 38, 3, 44, 19], ⟨78, false, (294687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [25, 14, 39, 4, 26, 19], ⟨237, false, (588003/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [25, 31, 42, 16, 12, 32, 30], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [23, 29, 41, 8, 46, 9], ⟨379, true, (169207/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [24, 30, 42, 9, 15, 5, 12], ⟨478, true, (166727/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 9, 44, 10, 51, 14, 42], ⟨236, true, (31961/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [25, 6, 8, 45, 50, 49], ⟨36, true, (106329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 39, 43, 1, 52, 19, 47], ⟨16, true, (130447/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (130447/1000000)⟩, ⟨36, true, (106329/1000000)⟩, ⟨236, true, (31961/250000)⟩, ⟨478, true, (166727/1000000)⟩, ⟨379, true, (169207/1000000)⟩, ⟨579, true, (14901/125000)⟩, ⟨237, false, (588003/1000000)⟩, ⟨78, false, (294687/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [12, 34], ⟨89, true, (702137/1000000)⟩⟩, ⟨.polynomial 25, [2, 1, 43], ⟨13, true, (20611/62500)⟩⟩, ⟨.polynomial 34, [34, 48, 6], ⟨37, false, (571281/1000000)⟩⟩, ⟨.polynomial 26, [53, 50, 12], ⟨48, true, (331377/1000000)⟩⟩, ⟨.polynomial 27, [53, 50, 9], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 28, [7, 49, 45], ⟨237, true, (78461/250000)⟩⟩, ⟨.polynomial 9, [2, 21, 5, 45, 35], ⟨489, true, (3017/25000)⟩⟩, ⟨.polynomial 12, [2, 0, 6, 45, 37], ⟨589, true, (122187/1000000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (122187/1000000)⟩, ⟨489, true, (3017/25000)⟩, ⟨237, true, (78461/250000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (331377/1000000)⟩, ⟨37, false, (571281/1000000)⟩, ⟨13, true, (20611/62500)⟩, ⟨89, true, (702137/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [54, 16, 7, 42, 36], ⟨789, true, (90449/500000)⟩⟩, ⟨.polynomial 31, [43, 7, 55, 51, 19, 50, 33], ⟨67, true, (94833/1000000)⟩⟩, ⟨.polynomial 18, [62, 44, 33, 0, 9, 50, 42], ⟨678, true, (102289/1000000)⟩⟩, ⟨.polynomial 32, [12, 1, 51], ⟨37, true, (147081/500000)⟩⟩, ⟨.polynomial 33, [2, 58, 46], ⟨69, true, (280833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [10, 53, 3, 14, 9, 56, 16], ⟨468, true, (18191/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [11, 54, 4, 15, 13, 37, 5], ⟨689, true, (54961/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [47, 19, 61, 3, 67, 42], ⟨78, false, (589373/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, false, (589373/1000000)⟩, ⟨689, true, (54961/250000)⟩, ⟨468, true, (18191/125000)⟩, ⟨69, true, (280833/1000000)⟩, ⟨37, true, (147081/500000)⟩, ⟨678, true, (102289/1000000)⟩, ⟨67, true, (94833/1000000)⟩, ⟨789, true, (90449/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 53, 64, 38, 11, 54, 52], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [45, 51, 63, 7, 13, 3, 10], ⟨478, true, (33379/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 7, 65, 8, 72, 12, 63], ⟨236, true, (15981/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [46, 4, 6, 66, 71, 70], ⟨36, true, (10633/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [26, 60, 64, 1, 73, 18, 68], ⟨16, true, (130449/1000000)⟩⟩, ⟨.polynomial 24, [10, 55], ⟨89, true, (702139/1000000)⟩⟩, ⟨.polynomial 25, [2, 1, 64], ⟨13, true, (329779/1000000)⟩⟩, ⟨.polynomial 26, [73, 70, 9], ⟨48, true, (41441/125000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (41441/125000)⟩, ⟨13, true, (329779/1000000)⟩, ⟨89, true, (702139/1000000)⟩, ⟨16, true, (130449/1000000)⟩, ⟨36, true, (10633/100000)⟩, ⟨236, true, (15981/125000)⟩, ⟨478, true, (33379/200000)⟩, ⟨579, true, (119209/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨48, true, (41441/125000)⟩, ⟨13, true, (329779/1000000)⟩, ⟨89, true, (702139/1000000)⟩, ⟨36, true, (10633/100000)⟩, ⟨236, true, (15981/125000)⟩, ⟨478, true, (33379/200000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨69, true, (280833/1000000)⟩, ⟨589, true, (122187/1000000)⟩, ⟨37, false, (571281/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (13435629/25100000)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10531965033/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 5, 6, 7, 11, 16, 21, 48, 49, 52, 53, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [27, 25, 6], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 28, [5, 25, 21], ⟨237, true, (39231/125000)⟩⟩, ⟨.polynomial 9, [2, 10, 4, 21, 15], ⟨489, true, (30179/250000)⟩⟩, ⟨.polynomial 12, [2, 0, 5, 21, 17], ⟨589, true, (611/5000)⟩⟩, ⟨.polynomial 31, [19, 5, 29, 26, 11, 25, 14], ⟨67, true, (47417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 25, 0, 8, 5, 28, 10], ⟨468, true, (9099/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [18, 21, 31, 1, 6, 0, 3], ⟨478, true, (166957/1000000)⟩⟩, ⟨.polynomial 26, [35, 33, 1], ⟨48, true, (5181/15625)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (5181/15625)⟩, ⟨478, true, (166957/1000000)⟩, ⟨468, true, (9099/62500)⟩, ⟨67, true, (47417/500000)⟩, ⟨589, true, (611/5000)⟩, ⟨489, true, (30179/250000)⟩, ⟨237, true, (39231/125000)⟩, ⟨59, true, (305209/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [0, 4, 10, 27, 21], ⟨489, true, (120729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 29, 4, 12, 1, 32, 2], ⟨468, true, (36401/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [22, 25, 35, 5, 2, 0, 1], ⟨478, true, (8349/50000)⟩⟩, ⟨.polynomial 26, [39, 37, 1], ⟨48, true, (82901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [21, 32, 7, 15, 0, 35, 1], ⟨468, true, (36403/250000)⟩⟩, ⟨.polynomial 26, [41, 39, 0], ⟨48, true, (82903/250000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (82903/250000)⟩, ⟨468, true, (36403/250000)⟩, ⟨48, true, (82901/250000)⟩, ⟨478, true, (8349/50000)⟩, ⟨468, true, (36401/250000)⟩, ⟨489, true, (120729/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-82903/250000),[])]
def factor1 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-39231/125000),[])]
namespace CoordinateRelation2
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation2
def factor2 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation3
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation3
def factor3 : Polynomial := [((13435629/25100000),[4, 13]), ((95349877/125500000),[2, 13]), ((-13435629/25100000),[12]), ((-95349877/125500000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (82903/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((82903/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (39231/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((39231/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation2.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation2.rel.index facts true).getD [] = (CoordinateRelation2.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation2.rel.terms) hs (by decide +kernel) hr
    unfold factor2
    norm_num [CoordinateRelation2.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation3.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (13435629/25100000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((13435629/25100000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor3
    norm_num [CoordinateRelation3.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(5949/12500)), ((717351/1000000),(220/251)), ((452709/1000000),(220/251)), ((529671/1000000),(220/251)), ((266641/500000),(220/251)), ((173129/500000),(110777/200000)), ((43301/200000),(413333/1000000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(544883/1000000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(452709/1000000)⟩, ⟨0,11,false,(544883/1000000)⟩, ⟨1,1,false,(5949/12500)⟩, ⟨2,6,true,(171017/500000)⟩, ⟨3,7,false,(413333/1000000)⟩, ⟨2,6,true,(173129/500000)⟩, ⟨4,5,true,(266641/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  exact coordinate_bounds p hbox hs hstate21


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmpp
