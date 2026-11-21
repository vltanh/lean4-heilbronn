module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmmm

/-! The scalar contradiction of the AB/EF route Rppmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmpm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-889302219561/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-15227981645269/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((938375245859/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((37270298598397/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8300038895529/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨689, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,9) false (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6101507877911/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6101507877911/11000000000000))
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
    cap_seed hs (0,2,3) true (105496209/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((105496209/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(1,[237, 69]), (-1,[379, 26]), (-1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [[(-1,[27, 389]), (1,[278, 39]), (-1,[78, 239]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 9 2 3 5 7
def clause : Clause := [[(1,[235, 179]), (-1,[357, 129]), (-1,[257, 139]), (-1,[237, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,7,5,9,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(1,[58, 279]), (-1,[589, 27]), (-1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (-1,[68, 79]), (1,[69, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (-1,[579, 28]), (1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 86, 52], ⟨69, false, (368683/1000000)⟩⟩, ⟨.polynomial 1, [91, 65, 85, 80, 19], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [85, 70, 84, 72, 20], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [80, 69, 78, 74, 18], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [79, 68, 76, 70, 19], ⟨69, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [95, 50, 88, 66, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [0, 53, 84, 54, 26], ⟨389, true, (101989/1000000)⟩⟩, ⟨.polynomial 7, [70, 55, 68, 56, 19], ⟨138, true, (100951/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (100951/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨69, true, (120173/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨69, false, (368683/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 43, 78, 58, 25], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 9, [80, 44, 79, 45, 26], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 10, [69, 39, 64, 49, 15], ⟨149, true, (59389/500000)⟩⟩, ⟨.polynomial 11, [86, 36, 77, 42, 10], ⟨468, true, (28151/200000)⟩⟩, ⟨.polynomial 12, [6, 48, 83, 60, 27], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [86, 3, 77, 49, 27], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 14, [92, 43, 82, 5, 16], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 15, [73, 44, 69, 50, 15], ⟨259, true, (19549/200000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (19549/200000)⟩, ⟨59, true, (10839/100000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨468, true, (28151/200000)⟩, ⟨149, true, (59389/500000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 94, 43, 106, 0, 96, 35], ⟨279, true, (114617/1000000)⟩⟩, ⟨.polynomial 17, [72, 89, 69, 93, 71, 92, 40], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 18, [58, 104, 1, 99, 78, 85, 17], ⟨237, true, (30687/250000)⟩⟩, ⟨.polynomial 19, [46, 13, 59, 90, 10, 84, 32], ⟨357, true, (119023/1000000)⟩⟩, ⟨.polynomial 20, [64, 84, 61, 88, 12, 15, 38], ⟨168, true, (20331/200000)⟩⟩, ⟨.polynomial 21, [101, 5, 61, 109, 99, 77, 32], ⟨79, true, (15639/100000)⟩⟩, ⟨.polynomial 22, [98, 78, 55, 110, 96, 79, 30], ⟨17, true, (113337/1000000)⟩⟩, ⟨.polynomial 23, [106, 75, 14, 109, 8, 85, 41], ⟨256, true, (20223/200000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (20223/200000)⟩, ⟨17, true, (113337/1000000)⟩, ⟨79, true, (15639/100000)⟩, ⟨168, true, (20331/200000)⟩, ⟨357, true, (119023/1000000)⟩, ⟨237, true, (30687/250000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨279, true, (114617/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 76, 17, 110, 88, 86, 42], ⟨268, true, (98967/1000000)⟩⟩, ⟨.polynomial 25, [16, 110, 10, 6, 103, 81, 44], ⟨279, true, (123889/1000000)⟩⟩, ⟨.polynomial 26, [107, 0, 93, 86, 106, 78, 47], ⟨367, true, (114327/1000000)⟩⟩, ⟨.polynomial 27, [94, 78, 92, 79, 93, 1, 48], ⟨678, true, (114327/1000000)⟩⟩, ⟨.polynomial 28, [117, 68, 102, 88, 113, 75, 46], ⟨247, true, (66551/500000)⟩⟩, ⟨.polynomial 29, [117, 69, 85, 107, 114, 20, 38], ⟨57, true, (160999/1000000)⟩⟩, ⟨.polynomial 30, [115, 23, 95, 90, 28, 70, 48], ⟨278, true, (138589/1000000)⟩⟩, ⟨.polynomial 31, [1, 24, 96, 22, 102, 71, 49], ⟨578, true, (66543/500000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (66543/500000)⟩, ⟨278, true, (138589/1000000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨247, true, (66551/500000)⟩, ⟨678, true, (114327/1000000)⟩, ⟨367, true, (114327/1000000)⟩, ⟨279, true, (123889/1000000)⟩, ⟨268, true, (98967/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [91, 59, 21, 88, 86, 69, 38], ⟨157, true, (57921/500000)⟩⟩, ⟨.polynomial 33, [13, 87, 89, 75, 14, 62, 44], ⟨179, true, (93719/1000000)⟩⟩, ⟨.polynomial 34, [25, 101, 19, 7, 112, 62, 53], ⟨679, true, (19893/200000)⟩⟩, ⟨.polynomial 35, [22, 13, 106, 75, 29, 62, 54], ⟨789, true, (20277/200000)⟩⟩, ⟨.polynomial 36, [122, 31, 88], ⟨29, true, (306173/1000000)⟩⟩, ⟨.polynomial 37, [118, 104, 10], ⟨37, true, (300327/1000000)⟩⟩, ⟨.polynomial 38, [56, 16, 78], ⟨37, false, (29497/50000)⟩⟩, ⟨.polynomial 39, [113, 16, 72], ⟨14, true, (299337/1000000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (299337/1000000)⟩, ⟨37, false, (29497/50000)⟩, ⟨37, true, (300327/1000000)⟩, ⟨29, true, (306173/1000000)⟩, ⟨789, true, (20277/200000)⟩, ⟨679, true, (19893/200000)⟩, ⟨179, true, (93719/1000000)⟩, ⟨157, true, (57921/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨14, true, (299337/1000000)⟩, ⟨37, false, (29497/50000)⟩, ⟨37, true, (300327/1000000)⟩, ⟨29, true, (306173/1000000)⟩, ⟨789, true, (20277/200000)⟩, ⟨679, true, (19893/200000)⟩, ⟨179, true, (93719/1000000)⟩, ⟨157, true, (57921/500000)⟩, ⟨578, true, (66543/500000)⟩, ⟨278, true, (138589/1000000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨247, true, (66551/500000)⟩, ⟨678, true, (114327/1000000)⟩, ⟨367, true, (114327/1000000)⟩, ⟨279, true, (123889/1000000)⟩, ⟨268, true, (98967/1000000)⟩, ⟨256, true, (20223/200000)⟩, ⟨17, true, (113337/1000000)⟩, ⟨168, true, (20331/200000)⟩, ⟨357, true, (119023/1000000)⟩, ⟨237, true, (30687/250000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨468, true, (28151/200000)⟩, ⟨149, true, (59389/500000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨69, true, (120173/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 83, 84, 86, 87, 88, 89, 90, 92, 93, 95, 96, 99, 101, 104, 106, 107, 108, 109, 111, 114, 115, 118, 121, 122, 123, 125, 126, 127, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [90, 84, 25], ⟨48, true, (65351/200000)⟩⟩, ⟨.polynomial 41, [11, 48, 9], ⟨78, false, (58241/100000)⟩⟩, ⟨.polynomial 42, [87, 86, 14], ⟨78, true, (300327/1000000)⟩⟩, ⟨.polynomial 43, [23, 83, 22], ⟨235, true, (334771/1000000)⟩⟩, ⟨.polynomial 44, [24, 18, 73], ⟨239, true, (339637/1000000)⟩⟩, ⟨.polynomial 45, [16, 19, 66], ⟨249, true, (349991/1000000)⟩⟩, ⟨.polynomial 46, [86, 15, 14], ⟨258, true, (14587/40000)⟩⟩, ⟨.polynomial 47, [86, 22, 25], ⟨128, true, (146811/500000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (146811/500000)⟩, ⟨258, true, (14587/40000)⟩, ⟨249, true, (349991/1000000)⟩, ⟨239, true, (339637/1000000)⟩, ⟨235, true, (334771/1000000)⟩, ⟨78, true, (300327/1000000)⟩, ⟨78, false, (58241/100000)⟩, ⟨48, true, (65351/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [87, 85, 29], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 49, [18, 23, 13], ⟨289, true, (363863/1000000)⟩⟩, ⟨.polynomial 50, [80, 79, 16], ⟨139, true, (279719/1000000)⟩⟩, ⟨.polynomial 51, [24, 80, 16], ⟨369, true, (38349/125000)⟩⟩, ⟨.polynomial 52, [24, 17, 16], ⟨689, true, (315177/1000000)⟩⟩, ⟨.polynomial 53, [12, 69], ⟨248, true, (106363/1000000)⟩⟩, ⟨.polynomial 54, [109, 12], ⟨28, true, (751/6250)⟩⟩, ⟨.polynomial 55, [110, 69], ⟨279, true, (63861/500000)⟩⟩]
def state6 : List Endpoint := [⟨279, true, (63861/500000)⟩, ⟨28, true, (751/6250)⟩, ⟨248, true, (106363/1000000)⟩, ⟨689, true, (315177/1000000)⟩, ⟨369, true, (38349/125000)⟩, ⟨139, true, (279719/1000000)⟩, ⟨289, true, (363863/1000000)⟩, ⟨129, true, (298813/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [12, 57], ⟨234, true, (27243/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [72, 33, 48, 113, 103, 8, 77], ⟨169, true, (25769/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 95, 48, 114, 28, 98, 77], ⟨567, true, (261/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [71, 38, 29, 21, 110, 41], ⟨79, true, (20577/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [21, 33, 105, 112, 111, 0], ⟨69, true, (67677/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [22, 34, 106, 113, 53, 93, 28], ⟨156, true, (161037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [73, 10, 1, 114, 21, 96, 45], ⟨468, true, (180037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [74, 92, 3, 25, 120, 66, 59], ⟨127, false, (68033/125000)⟩⟩]
def state7 : List Endpoint := [⟨127, false, (68033/125000)⟩, ⟨468, true, (180037/1000000)⟩, ⟨156, true, (161037/1000000)⟩, ⟨69, true, (67677/500000)⟩, ⟨79, true, (20577/125000)⟩, ⟨567, true, (261/2500)⟩, ⟨169, true, (25769/200000)⟩, ⟨234, true, (27243/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [75, 93, 4, 26, 112, 48, 51], ⟨578, true, (166777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 88, 42, 114, 47, 90, 85], ⟨579, true, (949/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [74, 3, 110, 116, 77, 99, 55], ⟨369, false, (592923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [75, 4, 111, 117, 77, 61], ⟨456, false, (288817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [75, 3, 25, 38, 75], ⟨78, false, (548719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,8, false⟩, [76, 4, 26, 39, 14, 22], ⟨278, true, (73909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [77, 5, 27, 40, 82, 54], ⟨357, false, (397219/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [2, 43, 115, 116, 41, 119], ⟨56, true, (14491/100000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (14491/100000)⟩, ⟨357, false, (397219/1000000)⟩, ⟨278, true, (73909/500000)⟩, ⟨78, false, (548719/1000000)⟩, ⟨456, false, (288817/500000)⟩, ⟨369, false, (592923/1000000)⟩, ⟨579, true, (949/10000)⟩, ⟨578, true, (166777/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [3, 44, 116, 117, 12, 115], ⟨69, true, (145523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [4, 45, 117, 118, 85, 2, 57], ⟨356, false, (630149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [5, 46, 118, 119, 56, 8, 61], ⟨569, true, (24901/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [81, 22, 2, 119, 133, 117, 30], ⟨236, true, (119169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [82, 40, 16, 33, 134, 118, 31], ⟨237, true, (177509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [81, 56, 117, 0, 28, 26, 97], ⟨179, true, (148593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [82, 57, 118, 1, 115, 26, 3], ⟨679, true, (120961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [81, 108, 23, 2, 96, 93], ⟨27, false, (231691/500000)⟩⟩]
def state9 : List Endpoint := [⟨27, false, (231691/500000)⟩, ⟨679, true, (120961/1000000)⟩, ⟨179, true, (148593/1000000)⟩, ⟨237, true, (177509/1000000)⟩, ⟨236, true, (119169/1000000)⟩, ⟨569, true, (24901/250000)⟩, ⟨356, false, (630149/1000000)⟩, ⟨69, true, (145523/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨27, false, (231691/500000)⟩, ⟨679, true, (120961/1000000)⟩, ⟨179, true, (148593/1000000)⟩, ⟨237, true, (177509/1000000)⟩, ⟨236, true, (119169/1000000)⟩, ⟨569, true, (24901/250000)⟩, ⟨356, false, (630149/1000000)⟩, ⟨69, true, (145523/1000000)⟩, ⟨56, true, (14491/100000)⟩, ⟨278, true, (73909/500000)⟩, ⟨456, false, (288817/500000)⟩, ⟨369, false, (592923/1000000)⟩, ⟨579, true, (949/10000)⟩, ⟨578, true, (166777/1000000)⟩, ⟨127, false, (68033/125000)⟩, ⟨468, true, (180037/1000000)⟩, ⟨156, true, (161037/1000000)⟩, ⟨567, true, (261/2500)⟩, ⟨169, true, (25769/200000)⟩, ⟨234, true, (27243/250000)⟩, ⟨279, true, (63861/500000)⟩, ⟨248, true, (106363/1000000)⟩, ⟨289, true, (363863/1000000)⟩, ⟨128, true, (146811/500000)⟩, ⟨258, true, (14587/40000)⟩, ⟨249, true, (349991/1000000)⟩, ⟨78, true, (300327/1000000)⟩, ⟨14, true, (299337/1000000)⟩, ⟨37, true, (300327/1000000)⟩, ⟨29, true, (306173/1000000)⟩, ⟨789, true, (20277/200000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨367, true, (114327/1000000)⟩, ⟨256, true, (20223/200000)⟩, ⟨59, true, (10839/100000)⟩, ⟨149, true, (59389/500000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 30, 32, 33, 34, 37, 40, 42, 43, 44, 50, 53, 56, 62, 66, 68, 69, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [42, 13, 9, 81, 29, 34, 84], ⟨79, true, (212577/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [42, 19, 79, 81, 83, 26], ⟨246, true, (170413/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [43, 20, 80, 82, 25, 24], ⟨268, true, (53661/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 21, 81, 83, 22, 79, 77], ⟨346, true, (179797/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [45, 22, 82, 84, 87, 40, 41], ⟨368, true, (19153/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [46, 23, 83, 85, 50, 40], ⟨146, false, (285481/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [17, 7, 76, 38, 83, 74, 72], ⟨457, true, (128397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 24, 70, 0, 34, 45, 95], ⟨17, true, (132677/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (132677/1000000)⟩, ⟨457, true, (128397/1000000)⟩, ⟨146, false, (285481/500000)⟩, ⟨368, true, (19153/200000)⟩, ⟨346, true, (179797/1000000)⟩, ⟨268, true, (53661/500000)⟩, ⟨246, true, (170413/1000000)⟩, ⟨79, true, (212577/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [18, 25, 71, 1, 29, 32, 5], ⟨278, true, (37041/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 69, 72, 73, 84, 45, 4], ⟨378, true, (18949/200000)⟩⟩, ⟨.polynomial 57, [92, 51], ⟨249, true, (193803/500000)⟩⟩, ⟨.polynomial 58, [108, 102, 9], ⟨24, true, (356413/1000000)⟩⟩, ⟨.polynomial 59, [109, 20, 45], ⟨25, true, (13561/40000)⟩⟩, ⟨.polynomial 0, [110, 20, 91], ⟨29, true, (331523/1000000)⟩⟩, ⟨.polynomial 60, [107, 105, 10], ⟨34, true, (365797/1000000)⟩⟩, ⟨.polynomial 61, [69, 14, 85], ⟨37, false, (533753/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, false, (533753/1000000)⟩, ⟨34, true, (365797/1000000)⟩, ⟨29, true, (331523/1000000)⟩, ⟨25, true, (13561/40000)⟩, ⟨24, true, (356413/1000000)⟩, ⟨249, true, (193803/500000)⟩, ⟨378, true, (18949/200000)⟩, ⟨278, true, (37041/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [106, 47, 9], ⟨45, true, (95599/250000)⟩⟩, ⟨.polynomial 63, [107, 9, 81], ⟨14, true, (318677/1000000)⟩⟩, ⟨.polynomial 64, [109, 103, 33], ⟨48, true, (366037/1000000)⟩⟩, ⟨.polynomial 65, [109, 18, 81], ⟨49, true, (398577/1000000)⟩⟩, ⟨.polynomial 66, [24, 100, 92], ⟨123, true, (305169/1000000)⟩⟩, ⟨.polynomial 67, [24, 41, 91], ⟨239, true, (398231/1000000)⟩⟩, ⟨.polynomial 68, [55, 102, 38], ⟨125, true, (22197/62500)⟩⟩, ⟨.polynomial 69, [104, 14, 36], ⟨258, true, (407941/1000000)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (407941/1000000)⟩, ⟨125, true, (22197/62500)⟩, ⟨239, true, (398231/1000000)⟩, ⟨123, true, (305169/1000000)⟩, ⟨49, true, (398577/1000000)⟩, ⟨48, true, (366037/1000000)⟩, ⟨14, true, (318677/1000000)⟩, ⟨45, true, (95599/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [104, 102, 42], ⟨129, true, (62969/200000)⟩⟩, ⟨.polynomial 71, [16, 45, 55], ⟨289, true, (377271/1000000)⟩⟩, ⟨.polynomial 72, [97, 96, 28], ⟨139, true, (334593/1000000)⟩⟩, ⟨.polynomial 73, [20, 90, 44], ⟨456, true, (325797/1000000)⟩⟩, ⟨.polynomial 2, [123, 115, 122, 62, 82], ⟨15, true, (56463/500000)⟩⟩, ⟨.polynomial 74, [122, 28, 121, 115, 13], ⟨69, true, (3949/25000)⟩⟩, ⟨.polynomial 75, [129, 67, 122, 113, 77], ⟨38, true, (9831/100000)⟩⟩, ⟨.polynomial 6, [0, 105, 123, 106, 87], ⟨389, true, (102273/1000000)⟩⟩]
def state13 : List Endpoint := [⟨389, true, (102273/1000000)⟩, ⟨38, true, (9831/100000)⟩, ⟨69, true, (3949/25000)⟩, ⟨15, true, (56463/500000)⟩, ⟨456, true, (325797/1000000)⟩, ⟨139, true, (334593/1000000)⟩, ⟨289, true, (377271/1000000)⟩, ⟨129, true, (62969/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨389, true, (102273/1000000)⟩, ⟨38, true, (9831/100000)⟩, ⟨69, true, (3949/25000)⟩, ⟨15, true, (56463/500000)⟩, ⟨456, true, (325797/1000000)⟩, ⟨139, true, (334593/1000000)⟩, ⟨289, true, (377271/1000000)⟩, ⟨129, true, (62969/200000)⟩, ⟨258, true, (407941/1000000)⟩, ⟨125, true, (22197/62500)⟩, ⟨239, true, (398231/1000000)⟩, ⟨123, true, (305169/1000000)⟩, ⟨49, true, (398577/1000000)⟩, ⟨48, true, (366037/1000000)⟩, ⟨14, true, (318677/1000000)⟩, ⟨45, true, (95599/250000)⟩, ⟨37, false, (533753/1000000)⟩, ⟨34, true, (365797/1000000)⟩, ⟨29, true, (331523/1000000)⟩, ⟨25, true, (13561/40000)⟩, ⟨24, true, (356413/1000000)⟩, ⟨249, true, (193803/500000)⟩, ⟨378, true, (18949/200000)⟩, ⟨457, true, (128397/1000000)⟩, ⟨146, false, (285481/500000)⟩, ⟨79, true, (212577/1000000)⟩, ⟨27, false, (231691/500000)⟩, ⟨679, true, (120961/1000000)⟩, ⟨237, true, (177509/1000000)⟩, ⟨236, true, (119169/1000000)⟩, ⟨569, true, (24901/250000)⟩, ⟨356, false, (630149/1000000)⟩, ⟨456, false, (288817/500000)⟩, ⟨579, true, (949/10000)⟩, ⟨578, true, (166777/1000000)⟩, ⟨127, false, (68033/125000)⟩, ⟨567, true, (261/2500)⟩, ⟨78, true, (300327/1000000)⟩, ⟨37, true, (300327/1000000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 31, 32, 33, 35, 36, 37, 38, 42, 44, 45, 46, 49, 58, 60, 63, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [11, 74, 82, 75, 51], ⟨138, true, (52319/500000)⟩⟩, ⟨.polynomial 8, [95, 67, 41, 77, 56], ⟨359, true, (5647/50000)⟩⟩, ⟨.polynomial 9, [90, 68, 42, 69, 57], ⟨589, true, (27037/250000)⟩⟩, ⟨.polynomial 10, [84, 65, 10, 71, 48], ⟨149, true, (124089/1000000)⟩⟩, ⟨.polynomial 12, [5, 71, 92, 78, 58], ⟨358, true, (1529/15625)⟩⟩, ⟨.polynomial 13, [18, 2, 88, 72, 58], ⟨489, true, (297/2500)⟩⟩, ⟨.polynomial 14, [97, 68, 92, 4, 48], ⟨59, true, (108761/1000000)⟩⟩, ⟨.polynomial 15, [28, 69, 14, 73, 48], ⟨259, true, (15381/125000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (15381/125000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨489, true, (297/2500)⟩, ⟨358, true, (1529/15625)⟩, ⟨149, true, (124089/1000000)⟩, ⟨589, true, (27037/250000)⟩, ⟨359, true, (5647/50000)⟩, ⟨138, true, (52319/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [38, 106, 85, 102, 0, 100, 64], ⟨256, true, (101567/1000000)⟩⟩, ⟨.polynomial 77, [89, 22, 43, 29, 17, 98, 64], ⟨278, true, (38093/200000)⟩⟩, ⟨.polynomial 17, [89, 22, 87, 24, 17, 100, 70], ⟨169, true, (34777/250000)⟩⟩, ⟨.polynomial 78, [33, 4, 11, 50, 80, 99, 68], ⟨789, true, (104179/1000000)⟩⟩, ⟨.polynomial 19, [45, 13, 81, 100, 10, 49, 64], ⟨357, true, (122979/1000000)⟩⟩, ⟨.polynomial 22, [27, 93, 77, 32, 102, 22, 61], ⟨17, true, (27303/200000)⟩⟩, ⟨.polynomial 79, [79, 94, 77, 23, 78, 5, 62], ⟨167, true, (49581/500000)⟩⟩, ⟨.polynomial 23, [109, 92, 13, 111, 8, 44, 71], ⟨256, true, (104853/1000000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (104853/1000000)⟩, ⟨167, true, (49581/500000)⟩, ⟨17, true, (27303/200000)⟩, ⟨357, true, (122979/1000000)⟩, ⟨789, true, (104179/1000000)⟩, ⟨169, true, (34777/250000)⟩, ⟨278, true, (38093/200000)⟩, ⟨256, true, (101567/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [13, 111, 99, 96, 9, 6, 69], ⟨279, true, (26339/200000)⟩⟩, ⟨.polynomial 26, [109, 0, 102, 27, 55, 94, 76], ⟨367, true, (139203/1000000)⟩⟩, ⟨.polynomial 81, [108, 24, 102, 39, 31, 95, 77], ⟨468, true, (47403/250000)⟩⟩, ⟨.polynomial 27, [104, 25, 56, 96, 103, 2, 78], ⟨678, true, (16961/125000)⟩⟩, ⟨.polynomial 28, [40, 89, 109, 30, 115, 93, 76], ⟨247, true, (154891/1000000)⟩⟩, ⟨.polynomial 29, [40, 90, 101, 112, 116, 19, 70], ⟨57, true, (169433/1000000)⟩⟩, ⟨.polynomial 32, [103, 55, 18, 102, 29, 45, 68], ⟨157, true, (33607/250000)⟩⟩, ⟨.polynomial 82, [121, 11, 33, 60, 41, 45, 79], ⟨278, true, (9573/50000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (9573/50000)⟩, ⟨157, true, (33607/250000)⟩, ⟨57, true, (169433/1000000)⟩, ⟨247, true, (154891/1000000)⟩, ⟨678, true, (16961/125000)⟩, ⟨468, true, (47403/250000)⟩, ⟨367, true, (139203/1000000)⟩, ⟨279, true, (26339/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [41, 57, 100, 49, 39, 93, 81], ⟨479, true, (110133/1000000)⟩⟩, ⟨.polynomial 35, [20, 50, 113, 94, 26, 58, 82], ⟨789, true, (108013/1000000)⟩⟩, ⟨.polynomial 36, [122, 28, 103], ⟨29, true, (8599/25000)⟩⟩, ⟨.polynomial 37, [119, 112, 9], ⟨37, true, (325203/1000000)⟩⟩, ⟨.polynomial 39, [117, 14, 92], ⟨14, true, (64503/200000)⟩⟩, ⟨.polynomial 40, [119, 113, 10], ⟨48, true, (93903/250000)⟩⟩, ⟨.polynomial 42, [115, 114, 10], ⟨78, true, (40211/125000)⟩⟩, ⟨.polynomial 44, [59, 14, 100], ⟨239, true, (100551/250000)⟩⟩]
def state17 : List Endpoint := [⟨239, true, (100551/250000)⟩, ⟨78, true, (40211/125000)⟩, ⟨48, true, (93903/250000)⟩, ⟨14, true, (64503/200000)⟩, ⟨37, true, (325203/1000000)⟩, ⟨29, true, (8599/25000)⟩, ⟨789, true, (108013/1000000)⟩, ⟨479, true, (110133/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨239, true, (100551/250000)⟩, ⟨78, true, (40211/125000)⟩, ⟨48, true, (93903/250000)⟩, ⟨14, true, (64503/200000)⟩, ⟨37, true, (325203/1000000)⟩, ⟨29, true, (8599/25000)⟩, ⟨789, true, (108013/1000000)⟩, ⟨479, true, (110133/1000000)⟩, ⟨278, true, (9573/50000)⟩, ⟨157, true, (33607/250000)⟩, ⟨57, true, (169433/1000000)⟩, ⟨247, true, (154891/1000000)⟩, ⟨678, true, (16961/125000)⟩, ⟨367, true, (139203/1000000)⟩, ⟨279, true, (26339/200000)⟩, ⟨256, true, (104853/1000000)⟩, ⟨167, true, (49581/500000)⟩, ⟨357, true, (122979/1000000)⟩, ⟨169, true, (34777/250000)⟩, ⟨259, true, (15381/125000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨489, true, (297/2500)⟩, ⟨358, true, (1529/15625)⟩, ⟨149, true, (124089/1000000)⟩, ⟨589, true, (27037/250000)⟩, ⟨359, true, (5647/50000)⟩, ⟨138, true, (52319/500000)⟩, ⟨389, true, (102273/1000000)⟩, ⟨38, true, (9831/100000)⟩, ⟨69, true, (3949/25000)⟩, ⟨15, true, (56463/500000)⟩, ⟨456, true, (325797/1000000)⟩, ⟨139, true, (334593/1000000)⟩, ⟨37, false, (533753/1000000)⟩, ⟨146, false, (285481/500000)⟩, ⟨79, true, (212577/1000000)⟩, ⟨27, false, (231691/500000)⟩, ⟨679, true, (120961/1000000)⟩, ⟨356, false, (630149/1000000)⟩, ⟨456, false, (288817/500000)⟩, ⟨579, true, (949/10000)⟩, ⟨578, true, (166777/1000000)⟩, ⟨127, false, (68033/125000)⟩, ⟨567, true, (261/2500)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 48, 56, 57, 58, 59, 63, 64, 65, 66, 67, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [11, 14, 7], ⟨249, true, (396719/1000000)⟩⟩, ⟨.polynomial 84, [79, 78, 17], ⟨127, true, (142581/500000)⟩⟩, ⟨.polynomial 48, [80, 78, 20], ⟨129, true, (81277/250000)⟩⟩, ⟨.polynomial 49, [11, 17, 9], ⟨289, true, (6737/15625)⟩⟩, ⟨.polynomial 51, [17, 73, 41], ⟨369, true, (88291/250000)⟩⟩, ⟨.polynomial 85, [48, 46, 17], ⟨568, true, (81373/200000)⟩⟩, ⟨.polynomial 52, [18, 43, 12], ⟨689, true, (182331/500000)⟩⟩, ⟨.polynomial 86, [4, 49], ⟨179, true, (152141/1000000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (152141/1000000)⟩, ⟨689, true, (182331/500000)⟩, ⟨568, true, (81373/200000)⟩, ⟨369, true, (88291/250000)⟩, ⟨289, true, (6737/15625)⟩, ⟨129, true, (81277/250000)⟩, ⟨127, true, (142581/500000)⟩, ⟨249, true, (396719/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 87, [39, 46], ⟨345, true, (15639/125000)⟩⟩, ⟨.polynomial 88, [40, 43], ⟨145, true, (143961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [46, 87, 94, 105, 30, 29, 50], ⟨569, true, (103331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [47, 88, 95, 106, 96, 8, 3], ⟨169, true, (151453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 88, 41, 107, 22, 91, 52], ⟨567, true, (106133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [46, 26, 97, 104, 106, 23], ⟨56, true, (75221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [47, 27, 98, 105, 44, 86, 23], ⟨156, true, (173211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 10, 44, 106, 17, 89, 36], ⟨468, true, (214773/1000000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (214773/1000000)⟩, ⟨156, true, (173211/1000000)⟩, ⟨56, true, (75221/500000)⟩, ⟨567, true, (106133/1000000)⟩, ⟨169, true, (151453/1000000)⟩, ⟨569, true, (103331/1000000)⟩, ⟨145, true, (143961/1000000)⟩, ⟨345, true, (15639/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [75, 85, 51, 20, 79, 78], ⟨27, false, (459189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [76, 86, 52, 21, 45, 72], ⟨78, false, (66561/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [77, 87, 53, 22, 23, 70], ⟨279, false, (169847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [78, 88, 54, 23, 106, 41, 43], ⟨578, true, (83949/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [76, 14, 103, 6, 80, 42], ⟨356, false, (9629/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [77, 15, 104, 7, 80, 46, 48], ⟨369, false, (576673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 34, 105, 106, 32, 109], ⟨56, true, (377/2500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [5, 35, 106, 107, 58, 105], ⟨69, true, (31667/200000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (31667/200000)⟩, ⟨56, true, (377/2500)⟩, ⟨369, false, (576673/1000000)⟩, ⟨356, false, (9629/15625)⟩, ⟨578, true, (83949/500000)⟩, ⟨279, false, (169847/500000)⟩, ⟨78, false, (66561/125000)⟩, ⟨27, false, (459189/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 17, 0, 107, 121, 105, 24], ⟨236, true, (125807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [80, 31, 60, 26, 122, 106, 25], ⟨237, true, (206483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [79, 43, 105, 0, 23, 58, 90], ⟨179, true, (80373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [80, 44, 106, 1, 103, 22, 16], ⟨679, true, (25593/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 94, 26, 39, 47, 95, 92], ⟨579, true, (24047/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [76, 9, 37, 108, 34, 49, 111], ⟨79, true, (44131/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 18, 106, 108, 110, 29], ⟨246, true, (4451/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [77, 19, 107, 109, 112, 57, 58], ⟨368, true, (96413/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (96413/1000000)⟩, ⟨246, true, (4451/25000)⟩, ⟨79, true, (44131/200000)⟩, ⟨579, true, (24047/250000)⟩, ⟨679, true, (25593/200000)⟩, ⟨179, true, (80373/500000)⟩, ⟨237, true, (206483/1000000)⟩, ⟨236, true, (125807/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨368, true, (96413/1000000)⟩, ⟨246, true, (4451/25000)⟩, ⟨79, true, (44131/200000)⟩, ⟨579, true, (24047/250000)⟩, ⟨679, true, (25593/200000)⟩, ⟨179, true, (80373/500000)⟩, ⟨237, true, (206483/1000000)⟩, ⟨236, true, (125807/1000000)⟩, ⟨69, true, (31667/200000)⟩, ⟨56, true, (377/2500)⟩, ⟨369, false, (576673/1000000)⟩, ⟨356, false, (9629/15625)⟩, ⟨279, false, (169847/500000)⟩, ⟨78, false, (66561/125000)⟩, ⟨27, false, (459189/1000000)⟩, ⟨468, true, (214773/1000000)⟩, ⟨156, true, (173211/1000000)⟩, ⟨567, true, (106133/1000000)⟩, ⟨169, true, (151453/1000000)⟩, ⟨145, true, (143961/1000000)⟩, ⟨345, true, (15639/125000)⟩, ⟨289, true, (6737/15625)⟩, ⟨127, true, (142581/500000)⟩, ⟨249, true, (396719/1000000)⟩, ⟨78, true, (40211/125000)⟩, ⟨14, true, (64503/200000)⟩, ⟨37, true, (325203/1000000)⟩, ⟨789, true, (108013/1000000)⟩, ⟨479, true, (110133/1000000)⟩, ⟨57, true, (169433/1000000)⟩, ⟨247, true, (154891/1000000)⟩, ⟨367, true, (139203/1000000)⟩, ⟨279, true, (26339/200000)⟩, ⟨256, true, (104853/1000000)⟩, ⟨167, true, (49581/500000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨149, true, (124089/1000000)⟩, ⟨138, true, (52319/500000)⟩, ⟨389, true, (102273/1000000)⟩, ⟨15, true, (56463/500000)⟩, ⟨456, true, (325797/1000000)⟩, ⟨456, false, (288817/500000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 23, 28, 30, 31, 33, 35, 36, 38, 39, 42, 43, 45, 46, 47, 48, 52, 55, 58, 59, 62, 63, 71, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [44, 18, 73, 75, 47, 36], ⟨146, false, (114019/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 67, 32, 21, 41, 65], ⟨457, true, (34417/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [43, 19, 64, 0, 27, 41, 85], ⟨17, true, (69189/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 37, 65, 66, 74, 40, 3], ⟨378, true, (19091/200000)⟩⟩, ⟨.polynomial 58, [96, 90, 5], ⟨24, true, (9101/25000)⟩⟩, ⟨.polynomial 59, [97, 14, 38], ⟨25, true, (348653/1000000)⟩⟩, ⟨.polynomial 0, [98, 14, 79], ⟨29, true, (68867/200000)⟩⟩, ⟨.polynomial 61, [63, 9, 73], ⟨37, false, (21027/40000)⟩⟩]
def state22 : List Endpoint := [⟨37, false, (21027/40000)⟩, ⟨29, true, (68867/200000)⟩, ⟨25, true, (348653/1000000)⟩, ⟨24, true, (9101/25000)⟩, ⟨378, true, (19091/200000)⟩, ⟨17, true, (69189/500000)⟩, ⟨457, true, (34417/250000)⟩, ⟨146, false, (114019/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [93, 37, 6], ⟨45, true, (400101/1000000)⟩⟩, ⟨.polynomial 63, [94, 6, 72], ⟨14, true, (162189/500000)⟩⟩, ⟨.polynomial 64, [96, 90, 25], ⟨48, true, (400773/1000000)⟩⟩, ⟨.polynomial 66, [18, 86, 79], ⟨123, true, (311807/1000000)⟩⟩, ⟨.polynomial 67, [18, 44, 78], ⟨239, true, (215589/500000)⟩⟩, ⟨.polynomial 68, [46, 88, 29], ⟨125, true, (46383/125000)⟩⟩, ⟨.polynomial 70, [89, 87, 32], ⟨129, true, (337453/1000000)⟩⟩, ⟨.polynomial 72, [82, 81, 20], ⟨139, true, (173373/500000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (173373/500000)⟩, ⟨129, true, (337453/1000000)⟩, ⟨125, true, (46383/125000)⟩, ⟨239, true, (215589/500000)⟩, ⟨123, true, (311807/1000000)⟩, ⟨48, true, (400773/1000000)⟩, ⟨14, true, (162189/500000)⟩, ⟨45, true, (400101/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 89, [47, 82, 20], ⟨369, true, (45021/125000)⟩⟩, ⟨.polynomial 73, [15, 79, 34], ⟨456, true, (336801/1000000)⟩⟩, ⟨.polynomial 90, [80, 46, 22], ⟨469, true, (165549/500000)⟩⟩, ⟨.polynomial 2, [109, 101, 108, 54, 75], ⟨15, true, (2261/20000)⟩⟩, ⟨.polynomial 74, [108, 22, 107, 101, 12], ⟨69, true, (20227/125000)⟩⟩, ⟨.polynomial 75, [115, 59, 108, 99, 70], ⟨38, true, (49173/500000)⟩⟩, ⟨.polynomial 6, [0, 92, 109, 93, 80], ⟨389, true, (102283/1000000)⟩⟩, ⟨.polynomial 7, [11, 94, 101, 95, 74], ⟨138, true, (52787/500000)⟩⟩]
def state24 : List Endpoint := [⟨138, true, (52787/500000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨38, true, (49173/500000)⟩, ⟨69, true, (20227/125000)⟩, ⟨15, true, (2261/20000)⟩, ⟨469, true, (165549/500000)⟩, ⟨456, true, (336801/1000000)⟩, ⟨369, true, (45021/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 8, [114, 88, 59, 44, 79], ⟨359, true, (113259/1000000)⟩⟩, ⟨.polynomial 9, [109, 89, 60, 90, 80], ⟨589, true, (54099/500000)⟩⟩, ⟨.polynomial 10, [103, 87, 11, 45, 71], ⟨149, true, (135721/1000000)⟩⟩, ⟨.polynomial 12, [5, 92, 111, 98, 81], ⟨358, true, (97861/1000000)⟩⟩, ⟨.polynomial 13, [17, 2, 107, 93, 81], ⟨489, true, (123109/1000000)⟩⟩, ⟨.polynomial 14, [116, 90, 111, 4, 72], ⟨59, true, (27201/250000)⟩⟩, ⟨.polynomial 15, [53, 91, 15, 94, 72], ⟨259, true, (25721/200000)⟩⟩, ⟨.polynomial 91, [12, 9, 14, 20, 101, 111, 83], ⟨346, true, (112293/500000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (112293/500000)⟩, ⟨259, true, (25721/200000)⟩, ⟨59, true, (27201/250000)⟩, ⟨489, true, (123109/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨149, true, (135721/1000000)⟩, ⟨589, true, (54099/500000)⟩, ⟨359, true, (113259/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨346, true, (112293/500000)⟩, ⟨259, true, (25721/200000)⟩, ⟨59, true, (27201/250000)⟩, ⟨489, true, (123109/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨149, true, (135721/1000000)⟩, ⟨589, true, (54099/500000)⟩, ⟨359, true, (113259/1000000)⟩, ⟨138, true, (52787/500000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨38, true, (49173/500000)⟩, ⟨69, true, (20227/125000)⟩, ⟨15, true, (2261/20000)⟩, ⟨456, true, (336801/1000000)⟩, ⟨139, true, (173373/500000)⟩, ⟨129, true, (337453/1000000)⟩, ⟨125, true, (46383/125000)⟩, ⟨239, true, (215589/500000)⟩, ⟨48, true, (400773/1000000)⟩, ⟨14, true, (162189/500000)⟩, ⟨45, true, (400101/1000000)⟩, ⟨37, false, (21027/40000)⟩, ⟨29, true, (68867/200000)⟩, ⟨25, true, (348653/1000000)⟩, ⟨24, true, (9101/25000)⟩, ⟨378, true, (19091/200000)⟩, ⟨457, true, (34417/250000)⟩, ⟨79, true, (44131/200000)⟩, ⟨579, true, (24047/250000)⟩, ⟨679, true, (25593/200000)⟩, ⟨179, true, (80373/500000)⟩, ⟨237, true, (206483/1000000)⟩, ⟨236, true, (125807/1000000)⟩, ⟨356, false, (9629/15625)⟩, ⟨279, false, (169847/500000)⟩, ⟨78, false, (66561/125000)⟩, ⟨27, false, (459189/1000000)⟩, ⟨289, true, (6737/15625)⟩, ⟨127, true, (142581/500000)⟩, ⟨78, true, (40211/125000)⟩, ⟨37, true, (325203/1000000)⟩, ⟨789, true, (108013/1000000)⟩, ⟨247, true, (154891/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 37, 38, 39, 43, 44, 45, 46, 53, 54, 56, 58, 59, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [28, 10, 66, 84, 7, 39, 53], ⟨357, true, (125997/1000000)⟩⟩, ⟨.polynomial 22, [20, 77, 64, 24, 86, 17, 50], ⟨17, true, (5629/40000)⟩⟩, ⟨.polynomial 23, [92, 75, 9, 94, 4, 34, 59], ⟨256, true, (21151/200000)⟩⟩, ⟨.polynomial 25, [10, 94, 5, 34, 90, 79, 61], ⟨279, true, (3383/25000)⟩⟩, ⟨.polynomial 92, [65, 46, 9, 80, 68, 42, 38], ⟨145, true, (2463/15625)⟩⟩, ⟨.polynomial 26, [93, 1, 86, 22, 45, 78, 64], ⟨367, true, (29901/200000)⟩⟩, ⟨.polynomial 93, [89, 2, 87, 21, 4, 79, 65], ⟨167, true, (102861/1000000)⟩⟩, ⟨.polynomial 27, [88, 44, 46, 80, 87, 3, 66], ⟨678, true, (74457/500000)⟩⟩]
def state26 : List Endpoint := [⟨678, true, (74457/500000)⟩, ⟨167, true, (102861/1000000)⟩, ⟨367, true, (29901/200000)⟩, ⟨145, true, (2463/15625)⟩, ⟨279, true, (3383/25000)⟩, ⟨256, true, (21151/200000)⟩, ⟨17, true, (5629/40000)⟩, ⟨357, true, (125997/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [32, 74, 93, 25, 99, 78, 65], ⟨247, true, (159387/1000000)⟩⟩, ⟨.polynomial 29, [32, 75, 85, 96, 100, 16, 59], ⟨57, true, (170741/1000000)⟩⟩, ⟨.polynomial 32, [87, 38, 15, 86, 25, 36, 57], ⟨157, true, (35891/250000)⟩⟩, ⟨.polynomial 82, [105, 52, 28, 50, 33, 36, 68], ⟨278, true, (43277/200000)⟩⟩, ⟨.polynomial 35, [16, 39, 96, 78, 22, 40, 70], ⟨789, true, (21813/200000)⟩⟩, ⟨.polynomial 94, [33, 0, 78, 40, 31, 41, 67], ⟨479, true, (117179/1000000)⟩⟩, ⟨.polynomial 36, [106, 25, 87], ⟨29, true, (43477/125000)⟩⟩, ⟨.polynomial 95, [103, 101, 15], ⟨34, true, (205293/500000)⟩⟩]
def state27 : List Endpoint := [⟨34, true, (205293/500000)⟩, ⟨29, true, (43477/125000)⟩, ⟨479, true, (117179/1000000)⟩, ⟨789, true, (21813/200000)⟩, ⟨278, true, (43277/200000)⟩, ⟨157, true, (35891/250000)⟩, ⟨57, true, (170741/1000000)⟩, ⟨247, true, (159387/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [104, 97, 10], ⟨37, true, (67101/200000)⟩⟩, ⟨.polynomial 38, [0, 74, 44], ⟨379, false, (28317/100000)⟩⟩, ⟨.polynomial 39, [103, 16, 81], ⟨14, true, (13069/40000)⟩⟩, ⟨.polynomial 42, [100, 99, 11], ⟨78, true, (167457/500000)⟩⟩, ⟨.polynomial 44, [51, 16, 86], ⟨239, true, (434803/1000000)⟩⟩, ⟨.polynomial 45, [12, 17, 7], ⟨249, true, (205943/500000)⟩⟩, ⟨.polynomial 84, [97, 96, 15], ⟨127, true, (288861/1000000)⟩⟩, ⟨.polynomial 49, [11, 19, 10], ⟨289, true, (46077/100000)⟩⟩]
def state28 : List Endpoint := [⟨289, true, (46077/100000)⟩, ⟨127, true, (288861/1000000)⟩, ⟨249, true, (205943/500000)⟩, ⟨239, true, (434803/1000000)⟩, ⟨78, true, (167457/500000)⟩, ⟨14, true, (13069/40000)⟩, ⟨379, false, (28317/100000)⟩, ⟨37, true, (67101/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [18, 90, 53], ⟨369, true, (37047/100000)⟩⟩, ⟨.polynomial 52, [17, 54, 12], ⟨689, true, (48243/125000)⟩⟩, ⟨.polynomial 54, [117, 61], ⟨28, true, (8361/62500)⟩⟩, ⟨.polynomial 87, [40, 60], ⟨345, true, (133911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [64, 102, 109, 120, 30, 29, 56], ⟨569, true, (26327/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [65, 103, 110, 121, 111, 44, 59], ⟨169, true, (156229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [89, 103, 41, 122, 20, 106, 58], ⟨567, true, (13321/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [52, 25, 112, 119, 43, 100, 20], ⟨156, true, (87917/500000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (87917/500000)⟩, ⟨567, true, (13321/125000)⟩, ⟨169, true, (156229/1000000)⟩, ⟨569, true, (26327/250000)⟩, ⟨345, true, (133911/1000000)⟩, ⟨28, true, (8361/62500)⟩, ⟨689, true, (48243/125000)⟩, ⟨369, true, (37047/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [89, 7, 43, 120, 50, 103, 35], ⟨468, true, (232183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [90, 99, 60, 16, 93, 92], ⟨27, false, (91579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [91, 100, 61, 17, 44, 87], ⟨78, false, (523097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [92, 101, 62, 18, 20, 85], ⟨279, false, (13201/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [93, 102, 63, 19, 120, 40, 42], ⟨578, true, (84023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [91, 0, 17, 27, 95, 41], ⟨357, false, (10993/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [3, 30, 118, 119, 28, 122], ⟨56, true, (153739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [4, 31, 119, 120, 66, 118], ⟨69, true, (81307/500000)⟩⟩]
def state30 : List Endpoint := [⟨69, true, (81307/500000)⟩, ⟨56, true, (153739/1000000)⟩, ⟨357, false, (10993/31250)⟩, ⟨578, true, (84023/500000)⟩, ⟨279, false, (13201/40000)⟩, ⟨78, false, (523097/1000000)⟩, ⟨27, false, (91579/200000)⟩, ⟨468, true, (232183/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨69, true, (81307/500000)⟩, ⟨56, true, (153739/1000000)⟩, ⟨357, false, (10993/31250)⟩, ⟨279, false, (13201/40000)⟩, ⟨78, false, (523097/1000000)⟩, ⟨27, false, (91579/200000)⟩, ⟨468, true, (232183/1000000)⟩, ⟨156, true, (87917/500000)⟩, ⟨567, true, (13321/125000)⟩, ⟨169, true, (156229/1000000)⟩, ⟨569, true, (26327/250000)⟩, ⟨345, true, (133911/1000000)⟩, ⟨28, true, (8361/62500)⟩, ⟨689, true, (48243/125000)⟩, ⟨369, true, (37047/100000)⟩, ⟨289, true, (46077/100000)⟩, ⟨127, true, (288861/1000000)⟩, ⟨249, true, (205943/500000)⟩, ⟨239, true, (434803/1000000)⟩, ⟨78, true, (167457/500000)⟩, ⟨14, true, (13069/40000)⟩, ⟨379, false, (28317/100000)⟩, ⟨37, true, (67101/200000)⟩, ⟨34, true, (205293/500000)⟩, ⟨479, true, (117179/1000000)⟩, ⟨789, true, (21813/200000)⟩, ⟨57, true, (170741/1000000)⟩, ⟨247, true, (159387/1000000)⟩, ⟨678, true, (74457/500000)⟩, ⟨167, true, (102861/1000000)⟩, ⟨367, true, (29901/200000)⟩, ⟨145, true, (2463/15625)⟩, ⟨279, true, (3383/25000)⟩, ⟨256, true, (21151/200000)⟩, ⟨357, true, (125997/1000000)⟩, ⟨259, true, (25721/200000)⟩, ⟨59, true, (27201/250000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨149, true, (135721/1000000)⟩, ⟨138, true, (52787/500000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨456, true, (336801/1000000)⟩, ⟨139, true, (173373/500000)⟩, ⟨129, true, (337453/1000000)⟩, ⟨79, true, (44131/200000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 44, 45, 48, 49, 53, 54, 55, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [4, 28, 82, 83, 60, 2, 37], ⟨356, false, (304989/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [5, 29, 83, 84, 60, 22, 41], ⟨369, false, (114609/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 15, 2, 84, 98, 82, 20], ⟨236, true, (64633/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [58, 28, 47, 22, 99, 83, 21], ⟨237, true, (44721/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [57, 38, 82, 0, 47, 46, 67], ⟨179, true, (165243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [58, 39, 83, 1, 80, 19, 15], ⟨679, true, (32731/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 71, 22, 33, 41, 72, 69], ⟨579, true, (96777/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 16, 82, 84, 86, 24], ⟨246, true, (45129/250000)⟩⟩]
def state31 : List Endpoint := [⟨246, true, (45129/250000)⟩, ⟨579, true, (96777/1000000)⟩, ⟨679, true, (32731/250000)⟩, ⟨179, true, (165243/1000000)⟩, ⟨237, true, (44721/200000)⟩, ⟨236, true, (64633/500000)⟩, ⟨369, false, (114609/200000)⟩, ⟨356, false, (304989/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [55, 17, 83, 85, 88, 47, 48], ⟨368, true, (96567/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 18, 84, 86, 59, 47], ⟨146, false, (142049/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [9, 18, 40, 44, 99, 46, 10], ⟨79, true, (222157/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [9, 5, 79, 41, 22, 52, 77], ⟨457, true, (141913/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 41, 76, 77, 85, 51, 3], ⟨378, true, (95641/1000000)⟩⟩, ⟨.polynomial 58, [107, 101, 5], ⟨24, true, (91629/250000)⟩⟩, ⟨.polynomial 59, [108, 15, 47], ⟨25, true, (176247/500000)⟩⟩, ⟨.polynomial 0, [109, 15, 90], ⟨29, true, (174307/500000)⟩⟩]
def state32 : List Endpoint := [⟨29, true, (174307/500000)⟩, ⟨25, true, (176247/500000)⟩, ⟨24, true, (91629/250000)⟩, ⟨378, true, (95641/1000000)⟩, ⟨457, true, (141913/1000000)⟩, ⟨79, true, (222157/1000000)⟩, ⟨146, false, (142049/250000)⟩, ⟨368, true, (96567/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [75, 5, 84], ⟨37, false, (524173/1000000)⟩⟩, ⟨.polynomial 62, [104, 43, 5], ⟨45, true, (202827/500000)⟩⟩, ⟨.polynomial 64, [106, 100, 24], ⟨48, true, (418183/1000000)⟩⟩, ⟨.polynomial 66, [16, 96, 89], ⟨123, true, (157633/500000)⟩⟩, ⟨.polynomial 67, [16, 52, 88], ⟨239, true, (18077/40000)⟩⟩, ⟨.polynomial 68, [54, 98, 28], ⟨125, true, (374589/1000000)⟩⟩, ⟨.polynomial 70, [99, 97, 31], ⟨129, true, (342229/1000000)⟩⟩, ⟨.polynomial 72, [92, 91, 18], ⟨139, true, (351243/1000000)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (351243/1000000)⟩, ⟨129, true, (342229/1000000)⟩, ⟨125, true, (374589/1000000)⟩, ⟨239, true, (18077/40000)⟩, ⟨123, true, (157633/500000)⟩, ⟨48, true, (418183/1000000)⟩, ⟨45, true, (202827/500000)⟩, ⟨37, false, (524173/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 89, [54, 92, 18], ⟨369, true, (373429/1000000)⟩⟩, ⟨.polynomial 73, [13, 89, 33], ⟨456, true, (341481/1000000)⟩⟩, ⟨.polynomial 90, [90, 50, 20], ⟨469, true, (341103/1000000)⟩⟩, ⟨.polynomial 2, [119, 111, 118, 63, 86], ⟨15, true, (14133/125000)⟩⟩, ⟨.polynomial 96, [111, 109, 110, 17, 32], ⟨69, true, (162881/1000000)⟩⟩, ⟨.polynomial 75, [125, 69, 118, 109, 81], ⟨38, true, (98347/1000000)⟩⟩, ⟨.polynomial 7, [10, 103, 110, 104, 84], ⟨138, true, (106061/1000000)⟩⟩, ⟨.polynomial 8, [123, 97, 67, 42, 89], ⟨359, true, (22931/200000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (22931/200000)⟩, ⟨138, true, (106061/1000000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨69, true, (162881/1000000)⟩, ⟨15, true, (14133/125000)⟩, ⟨469, true, (341103/1000000)⟩, ⟨456, true, (341481/1000000)⟩, ⟨369, true, (373429/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [118, 98, 68, 99, 90], ⟨589, true, (27051/250000)⟩⟩, ⟨.polynomial 10, [112, 96, 10, 64, 81], ⟨149, true, (142159/1000000)⟩⟩, ⟨.polynomial 13, [15, 1, 115, 101, 90], ⟨489, true, (125261/1000000)⟩⟩, ⟨.polynomial 14, [124, 98, 119, 3, 81], ⟨59, true, (1703/15625)⟩⟩, ⟨.polynomial 15, [53, 99, 13, 102, 81], ⟨259, true, (66049/500000)⟩⟩, ⟨.polynomial 97, [115, 118, 30, 49, 0, 56, 93], ⟨279, true, (69441/500000)⟩⟩, ⟨.polynomial 91, [11, 8, 13, 19, 110, 120, 93], ⟨346, true, (23919/100000)⟩⟩, ⟨.polynomial 19, [32, 9, 107, 125, 7, 58, 94], ⟨357, true, (25661/200000)⟩⟩]
def state35 : List Endpoint := [⟨357, true, (25661/200000)⟩, ⟨346, true, (23919/100000)⟩, ⟨279, true, (69441/500000)⟩, ⟨259, true, (66049/500000)⟩, ⟨59, true, (1703/15625)⟩, ⟨489, true, (125261/1000000)⟩, ⟨149, true, (142159/1000000)⟩, ⟨589, true, (27051/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨357, true, (25661/200000)⟩, ⟨346, true, (23919/100000)⟩, ⟨279, true, (69441/500000)⟩, ⟨259, true, (66049/500000)⟩, ⟨59, true, (1703/15625)⟩, ⟨489, true, (125261/1000000)⟩, ⟨149, true, (142159/1000000)⟩, ⟨589, true, (27051/250000)⟩, ⟨359, true, (22931/200000)⟩, ⟨138, true, (106061/1000000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨69, true, (162881/1000000)⟩, ⟨15, true, (14133/125000)⟩, ⟨456, true, (341481/1000000)⟩, ⟨139, true, (351243/1000000)⟩, ⟨129, true, (342229/1000000)⟩, ⟨125, true, (374589/1000000)⟩, ⟨239, true, (18077/40000)⟩, ⟨48, true, (418183/1000000)⟩, ⟨45, true, (202827/500000)⟩, ⟨37, false, (524173/1000000)⟩, ⟨29, true, (174307/500000)⟩, ⟨25, true, (176247/500000)⟩, ⟨24, true, (91629/250000)⟩, ⟨378, true, (95641/1000000)⟩, ⟨457, true, (141913/1000000)⟩, ⟨79, true, (222157/1000000)⟩, ⟨579, true, (96777/1000000)⟩, ⟨679, true, (32731/250000)⟩, ⟨179, true, (165243/1000000)⟩, ⟨237, true, (44721/200000)⟩, ⟨236, true, (64633/500000)⟩, ⟨369, false, (114609/200000)⟩, ⟨356, false, (304989/500000)⟩, ⟨56, true, (153739/1000000)⟩, ⟨279, false, (13201/40000)⟩, ⟨78, false, (523097/1000000)⟩, ⟨27, false, (91579/200000)⟩, ⟨567, true, (13321/125000)⟩, ⟨345, true, (133911/1000000)⟩, ⟨289, true, (46077/100000)⟩, ⟨127, true, (288861/1000000)⟩, ⟨78, true, (167457/500000)⟩, ⟨14, true, (13069/40000)⟩, ⟨37, true, (67101/200000)⟩, ⟨34, true, (205293/500000)⟩, ⟨789, true, (21813/200000)⟩, ⟨247, true, (159387/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 48, 51, 55, 56, 59, 60, 62, 63, 65, 67, 77, 80, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 22, [43, 83, 70, 22, 92, 16, 56], ⟨17, true, (71017/500000)⟩⟩, ⟨.polynomial 23, [98, 81, 9, 100, 5, 32, 65], ⟨256, true, (106387/1000000)⟩⟩, ⟨.polynomial 92, [70, 49, 8, 85, 73, 43, 37], ⟨145, true, (83187/500000)⟩⟩, ⟨.polynomial 26, [98, 5, 91, 20, 47, 83, 69], ⟨367, true, (38827/250000)⟩⟩, ⟨.polynomial 93, [94, 6, 92, 19, 3, 84, 70], ⟨167, true, (52239/500000)⟩⟩, ⟨.polynomial 27, [93, 45, 47, 85, 92, 7, 71], ⟨678, true, (39173/250000)⟩⟩, ⟨.polynomial 28, [29, 79, 98, 23, 104, 83, 70], ⟨247, true, (4049/25000)⟩⟩, ⟨.polynomial 98, [41, 80, 45, 101, 95, 15, 39], ⟨57, true, (172619/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (172619/1000000)⟩, ⟨247, true, (4049/25000)⟩, ⟨678, true, (39173/250000)⟩, ⟨167, true, (52239/500000)⟩, ⟨367, true, (38827/250000)⟩, ⟨145, true, (83187/500000)⟩, ⟨256, true, (106387/1000000)⟩, ⟨17, true, (71017/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [92, 35, 14, 91, 23, 33, 62], ⟨157, true, (147121/1000000)⟩⟩, ⟨.polynomial 82, [110, 55, 26, 51, 30, 33, 73], ⟨278, true, (116069/500000)⟩⟩, ⟨.polynomial 83, [55, 37, 49, 36, 29, 83, 75], ⟨479, true, (122317/1000000)⟩⟩, ⟨.polynomial 35, [59, 37, 102, 84, 21, 38, 76], ⟨789, true, (109299/1000000)⟩⟩, ⟨.polynomial 36, [111, 23, 92], ⟨29, true, (348881/1000000)⟩⟩, ⟨.polynomial 95, [108, 106, 14], ⟨34, true, (42519/100000)⟩⟩, ⟨.polynomial 37, [109, 102, 10], ⟨37, true, (85327/250000)⟩⟩, ⟨.polynomial 38, [0, 79, 41], ⟨379, false, (55173/200000)⟩⟩]
def state37 : List Endpoint := [⟨379, false, (55173/200000)⟩, ⟨37, true, (85327/250000)⟩, ⟨34, true, (42519/100000)⟩, ⟨29, true, (348881/1000000)⟩, ⟨789, true, (109299/1000000)⟩, ⟨479, true, (122317/1000000)⟩, ⟨278, true, (116069/500000)⟩, ⟨157, true, (147121/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [108, 15, 86], ⟨14, true, (164017/500000)⟩⟩, ⟨.polynomial 42, [105, 104, 11], ⟨78, true, (85673/250000)⟩⟩, ⟨.polynomial 44, [48, 20, 91], ⟨239, true, (455487/1000000)⟩⟩, ⟨.polynomial 45, [12, 21, 8], ⟨249, true, (423159/1000000)⟩⟩, ⟨.polynomial 84, [102, 101, 15], ⟨127, true, (145239/500000)⟩⟩, ⟨.polynomial 49, [11, 23, 9], ⟨289, true, (480319/1000000)⟩⟩, ⟨.polynomial 51, [18, 95, 50], ⟨369, true, (11851/31250)⟩⟩, ⟨.polynomial 52, [17, 51, 11], ⟨689, true, (79383/200000)⟩⟩]
def state38 : List Endpoint := [⟨689, true, (79383/200000)⟩, ⟨369, true, (11851/31250)⟩, ⟨289, true, (480319/1000000)⟩, ⟨127, true, (145239/500000)⟩, ⟨249, true, (423159/1000000)⟩, ⟨239, true, (455487/1000000)⟩, ⟨78, true, (85673/250000)⟩, ⟨14, true, (164017/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [122, 60], ⟨28, true, (136337/1000000)⟩⟩, ⟨.polynomial 87, [38, 58], ⟨345, true, (34467/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [63, 107, 114, 125, 30, 29, 53], ⟨569, true, (106431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [64, 108, 115, 126, 116, 42, 56], ⟨169, true, (39573/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [94, 108, 39, 127, 20, 111, 55], ⟨567, true, (53491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [49, 25, 117, 124, 41, 105, 20], ⟨156, true, (88327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [94, 7, 41, 125, 48, 108, 35], ⟨468, true, (243501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [95, 104, 57, 16, 98, 97], ⟨27, false, (91531/200000)⟩⟩]
def state39 : List Endpoint := [⟨27, false, (91531/200000)⟩, ⟨468, true, (243501/1000000)⟩, ⟨156, true, (88327/500000)⟩, ⟨567, true, (53491/500000)⟩, ⟨169, true, (39573/250000)⟩, ⟨569, true, (106431/1000000)⟩, ⟨345, true, (34467/250000)⟩, ⟨28, true, (136337/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨27, false, (91531/200000)⟩, ⟨468, true, (243501/1000000)⟩, ⟨156, true, (88327/500000)⟩, ⟨567, true, (53491/500000)⟩, ⟨169, true, (39573/250000)⟩, ⟨569, true, (106431/1000000)⟩, ⟨345, true, (34467/250000)⟩, ⟨28, true, (136337/1000000)⟩, ⟨689, true, (79383/200000)⟩, ⟨369, true, (11851/31250)⟩, ⟨289, true, (480319/1000000)⟩, ⟨127, true, (145239/500000)⟩, ⟨249, true, (423159/1000000)⟩, ⟨239, true, (455487/1000000)⟩, ⟨78, true, (85673/250000)⟩, ⟨14, true, (164017/500000)⟩, ⟨379, false, (55173/200000)⟩, ⟨37, true, (85327/250000)⟩, ⟨34, true, (42519/100000)⟩, ⟨29, true, (348881/1000000)⟩, ⟨789, true, (109299/1000000)⟩, ⟨479, true, (122317/1000000)⟩, ⟨57, true, (172619/1000000)⟩, ⟨247, true, (4049/25000)⟩, ⟨678, true, (39173/250000)⟩, ⟨167, true, (52239/500000)⟩, ⟨367, true, (38827/250000)⟩, ⟨145, true, (83187/500000)⟩, ⟨256, true, (106387/1000000)⟩, ⟨357, true, (25661/200000)⟩, ⟨279, true, (69441/500000)⟩, ⟨259, true, (66049/500000)⟩, ⟨59, true, (1703/15625)⟩, ⟨149, true, (142159/1000000)⟩, ⟨589, true, (27051/250000)⟩, ⟨138, true, (106061/1000000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨456, true, (341481/1000000)⟩, ⟨139, true, (351243/1000000)⟩, ⟨129, true, (342229/1000000)⟩, ⟨79, true, (222157/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 38, 39, 41, 42, 45, 46, 47, 58, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [57, 66, 40, 17, 36, 53], ⟨78, false, (65169/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [58, 67, 41, 18, 20, 51], ⟨279, false, (324701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [59, 68, 42, 19, 86, 43, 36], ⟨578, true, (4203/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [57, 0, 17, 25, 61, 44], ⟨357, false, (341911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [3, 28, 84, 85, 26, 88], ⟨56, true, (154589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [4, 29, 85, 86, 45, 84], ⟨69, true, (81713/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 30, 86, 87, 64, 2, 47], ⟨356, false, (607327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 31, 87, 88, 64, 23, 49], ⟨369, false, (570851/1000000)⟩⟩]
def state40 : List Endpoint := [⟨369, false, (570851/1000000)⟩, ⟨356, false, (607327/1000000)⟩, ⟨69, true, (81713/500000)⟩, ⟨56, true, (154589/1000000)⟩, ⟨357, false, (341911/1000000)⟩, ⟨578, true, (4203/25000)⟩, ⟨279, false, (324701/1000000)⟩, ⟨78, false, (65169/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 16, 2, 88, 102, 86, 21], ⟨236, true, (131461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 29, 49, 23, 103, 87, 22], ⟨237, true, (9389/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 39, 86, 0, 49, 48, 71], ⟨179, true, (83681/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [62, 40, 87, 1, 84, 20, 16], ⟨679, true, (66269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 75, 23, 35, 43, 76, 73], ⟨579, true, (24287/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 17, 86, 88, 90, 25], ⟨246, true, (45589/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 18, 87, 89, 92, 49, 56], ⟨368, true, (96647/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 19, 88, 90, 63, 48], ⟨146, false, (113429/200000)⟩⟩]
def state41 : List Endpoint := [⟨146, false, (113429/200000)⟩, ⟨368, true, (96647/1000000)⟩, ⟨246, true, (45589/250000)⟩, ⟨579, true, (24287/250000)⟩, ⟨679, true, (66269/500000)⟩, ⟨179, true, (83681/500000)⟩, ⟨237, true, (9389/40000)⟩, ⟨236, true, (131461/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [9, 19, 42, 45, 103, 48, 10], ⟨79, true, (111771/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [9, 5, 83, 43, 23, 54, 81], ⟨457, true, (71949/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 43, 80, 81, 89, 53, 3], ⟨378, true, (95739/1000000)⟩⟩, ⟨.polynomial 58, [111, 105, 5], ⟨24, true, (92089/250000)⟩⟩, ⟨.polynomial 59, [112, 15, 48], ⟨25, true, (44247/125000)⟩⟩, ⟨.polynomial 0, [113, 15, 94], ⟨29, true, (174713/500000)⟩⟩, ⟨.polynomial 61, [79, 5, 88], ⟨37, false, (130697/250000)⟩⟩, ⟨.polynomial 62, [108, 45, 5], ⟨45, true, (409517/1000000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (409517/1000000)⟩, ⟨37, false, (130697/250000)⟩, ⟨29, true, (174713/500000)⟩, ⟨25, true, (44247/125000)⟩, ⟨24, true, (92089/250000)⟩, ⟨378, true, (95739/1000000)⟩, ⟨457, true, (71949/500000)⟩, ⟨79, true, (111771/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 64, [110, 104, 25], ⟨48, true, (429501/1000000)⟩⟩, ⟨.polynomial 65, [110, 8, 46], ⟨49, true, (438859/1000000)⟩⟩, ⟨.polynomial 66, [17, 101, 94], ⟨123, true, (317461/1000000)⟩⟩, ⟨.polynomial 67, [17, 57, 93], ⟨239, true, (466607/1000000)⟩⟩, ⟨.polynomial 68, [56, 103, 30], ⟨125, true, (376041/1000000)⟩⟩, ⟨.polynomial 70, [104, 102, 33], ⟨129, true, (86073/250000)⟩⟩, ⟨.polynomial 72, [97, 96, 19], ⟨139, true, (176681/500000)⟩⟩, ⟨.polynomial 89, [57, 97, 19], ⟨369, true, (190423/500000)⟩⟩]
def state43 : List Endpoint := [⟨369, true, (190423/500000)⟩, ⟨139, true, (176681/500000)⟩, ⟨129, true, (86073/250000)⟩, ⟨125, true, (376041/1000000)⟩, ⟨239, true, (466607/1000000)⟩, ⟨123, true, (317461/1000000)⟩, ⟨49, true, (438859/1000000)⟩, ⟨48, true, (429501/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 73, [14, 94, 35], ⟨456, true, (8597/25000)⟩⟩, ⟨.polynomial 2, [123, 115, 122, 65, 90], ⟨15, true, (56563/500000)⟩⟩, ⟨.polynomial 96, [115, 113, 114, 17, 33], ⟨69, true, (163673/1000000)⟩⟩, ⟨.polynomial 7, [8, 106, 113, 107, 87], ⟨138, true, (10637/100000)⟩⟩, ⟨.polynomial 8, [126, 100, 68, 42, 92], ⟨359, true, (28829/250000)⟩⟩, ⟨.polynomial 9, [121, 101, 69, 102, 93], ⟨589, true, (108229/1000000)⟩⟩, ⟨.polynomial 10, [115, 99, 8, 65, 84], ⟨149, true, (1827/12500)⟩⟩, ⟨.polynomial 13, [14, 1, 118, 104, 93], ⟨489, true, (126671/1000000)⟩⟩]
def state44 : List Endpoint := [⟨489, true, (126671/1000000)⟩, ⟨149, true, (1827/12500)⟩, ⟨589, true, (108229/1000000)⟩, ⟨359, true, (28829/250000)⟩, ⟨138, true, (10637/100000)⟩, ⟨69, true, (163673/1000000)⟩, ⟨15, true, (56563/500000)⟩, ⟨456, true, (8597/25000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨489, true, (126671/1000000)⟩, ⟨149, true, (1827/12500)⟩, ⟨589, true, (108229/1000000)⟩, ⟨359, true, (28829/250000)⟩, ⟨138, true, (10637/100000)⟩, ⟨69, true, (163673/1000000)⟩, ⟨15, true, (56563/500000)⟩, ⟨456, true, (8597/25000)⟩, ⟨369, true, (190423/500000)⟩, ⟨139, true, (176681/500000)⟩, ⟨129, true, (86073/250000)⟩, ⟨125, true, (376041/1000000)⟩, ⟨239, true, (466607/1000000)⟩, ⟨49, true, (438859/1000000)⟩, ⟨48, true, (429501/1000000)⟩, ⟨45, true, (409517/1000000)⟩, ⟨37, false, (130697/250000)⟩, ⟨29, true, (174713/500000)⟩, ⟨25, true, (44247/125000)⟩, ⟨24, true, (92089/250000)⟩, ⟨378, true, (95739/1000000)⟩, ⟨457, true, (71949/500000)⟩, ⟨79, true, (111771/500000)⟩, ⟨368, true, (96647/1000000)⟩, ⟨579, true, (24287/250000)⟩, ⟨679, true, (66269/500000)⟩, ⟨179, true, (83681/500000)⟩, ⟨237, true, (9389/40000)⟩, ⟨236, true, (131461/1000000)⟩, ⟨369, false, (570851/1000000)⟩, ⟨356, false, (607327/1000000)⟩, ⟨56, true, (154589/1000000)⟩, ⟨279, false, (324701/1000000)⟩, ⟨78, false, (65169/125000)⟩, ⟨27, false, (91531/200000)⟩, ⟨567, true, (53491/500000)⟩, ⟨345, true, (34467/250000)⟩, ⟨28, true, (136337/1000000)⟩, ⟨289, true, (480319/1000000)⟩, ⟨127, true, (145239/500000)⟩, ⟨249, true, (423159/1000000)⟩, ⟨78, true, (85673/250000)⟩, ⟨14, true, (164017/500000)⟩, ⟨37, true, (85327/250000)⟩, ⟨34, true, (42519/100000)⟩, ⟨789, true, (109299/1000000)⟩, ⟨247, true, (4049/25000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 40, 43, 46, 47, 50, 51, 52, 54, 55, 57, 58, 60, 63, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 14, [94, 68, 89, 3, 51], ⟨59, true, (109081/1000000)⟩⟩, ⟨.polynomial 15, [41, 69, 11, 72, 51], ⟨259, true, (67217/500000)⟩⟩, ⟨.polynomial 97, [85, 88, 26, 39, 0, 43, 63], ⟨279, true, (35327/250000)⟩⟩, ⟨.polynomial 19, [27, 50, 76, 94, 6, 44, 63], ⟨357, true, (129623/1000000)⟩⟩, ⟨.polynomial 22, [46, 87, 74, 22, 96, 15, 60], ⟨17, true, (71303/500000)⟩⟩, ⟨.polynomial 23, [102, 85, 8, 104, 4, 33, 69], ⟨256, true, (106759/1000000)⟩⟩, ⟨.polynomial 92, [74, 52, 7, 89, 77, 45, 38], ⟨145, true, (21431/125000)⟩⟩, ⟨.polynomial 26, [102, 4, 95, 19, 50, 87, 73], ⟨367, true, (3183/20000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (3183/20000)⟩, ⟨145, true, (21431/125000)⟩, ⟨256, true, (106759/1000000)⟩, ⟨17, true, (71303/500000)⟩, ⟨357, true, (129623/1000000)⟩, ⟨279, true, (35327/250000)⟩, ⟨259, true, (67217/500000)⟩, ⟨59, true, (109081/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 93, [98, 5, 96, 18, 3, 88, 74], ⟨167, true, (105327/1000000)⟩⟩, ⟨.polynomial 27, [97, 47, 50, 89, 96, 6, 75], ⟨678, true, (161681/1000000)⟩⟩, ⟨.polynomial 99, [24, 18, 10, 105, 23, 33, 70], ⟨346, true, (124227/500000)⟩⟩, ⟨.polynomial 28, [30, 84, 103, 23, 109, 88, 75], ⟨247, true, (163791/1000000)⟩⟩, ⟨.polynomial 98, [43, 85, 47, 106, 100, 15, 41], ⟨57, true, (10877/62500)⟩⟩, ⟨.polynomial 32, [97, 37, 14, 96, 23, 34, 67], ⟨157, true, (148953/1000000)⟩⟩, ⟨.polynomial 82, [115, 59, 26, 55, 31, 34, 78], ⟨278, true, (3031/12500)⟩⟩, ⟨.polynomial 83, [59, 39, 51, 37, 30, 88, 80], ⟨479, true, (6287/50000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (6287/50000)⟩, ⟨278, true, (3031/12500)⟩, ⟨157, true, (148953/1000000)⟩, ⟨57, true, (10877/62500)⟩, ⟨247, true, (163791/1000000)⟩, ⟨346, true, (124227/500000)⟩, ⟨678, true, (161681/1000000)⟩, ⟨167, true, (105327/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [64, 38, 107, 89, 63, 40, 81], ⟨789, true, (21899/200000)⟩⟩, ⟨.polynomial 36, [116, 22, 97], ⟨29, true, (349673/1000000)⟩⟩, ⟨.polynomial 95, [113, 111, 7], ⟨34, true, (217227/500000)⟩⟩, ⟨.polynomial 37, [114, 107, 11], ⟨37, true, (6903/20000)⟩⟩, ⟨.polynomial 38, [0, 84, 42], ⟨379, false, (135319/500000)⟩⟩, ⟨.polynomial 39, [113, 16, 91], ⟨14, true, (164303/500000)⟩⟩, ⟨.polynomial 42, [110, 109, 12], ⟨78, true, (347681/1000000)⟩⟩, ⟨.polynomial 44, [50, 20, 96], ⟨239, true, (469033/1000000)⟩⟩]
def state47 : List Endpoint := [⟨239, true, (469033/1000000)⟩, ⟨78, true, (347681/1000000)⟩, ⟨14, true, (164303/500000)⟩, ⟨379, false, (135319/500000)⟩, ⟨37, true, (6903/20000)⟩, ⟨34, true, (217227/500000)⟩, ⟨29, true, (349673/1000000)⟩, ⟨789, true, (21899/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [12, 21, 8], ⟨249, true, (430839/1000000)⟩⟩, ⟨.polynomial 84, [107, 106, 16], ⟨127, true, (291327/1000000)⟩⟩, ⟨.polynomial 49, [11, 23, 9], ⟨289, true, (493283/1000000)⟩⟩, ⟨.polynomial 51, [19, 100, 52], ⟨369, true, (24043/62500)⟩⟩, ⟨.polynomial 52, [18, 53, 11], ⟨689, true, (201857/500000)⟩⟩, ⟨.polynomial 54, [127, 62], ⟨28, true, (136813/1000000)⟩⟩, ⟨.polynomial 87, [37, 60], ⟨345, true, (139727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [65, 112, 119, 130, 30, 29, 55], ⟨569, true, (107149/1000000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (107149/1000000)⟩, ⟨345, true, (139727/1000000)⟩, ⟨28, true, (136813/1000000)⟩, ⟨689, true, (201857/500000)⟩, ⟨369, true, (24043/62500)⟩, ⟨289, true, (493283/1000000)⟩, ⟨127, true, (291327/1000000)⟩, ⟨249, true, (430839/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨569, true, (107149/1000000)⟩, ⟨345, true, (139727/1000000)⟩, ⟨28, true, (136813/1000000)⟩, ⟨689, true, (201857/500000)⟩, ⟨369, true, (24043/62500)⟩, ⟨289, true, (493283/1000000)⟩, ⟨127, true, (291327/1000000)⟩, ⟨249, true, (430839/1000000)⟩, ⟨239, true, (469033/1000000)⟩, ⟨78, true, (347681/1000000)⟩, ⟨14, true, (164303/500000)⟩, ⟨379, false, (135319/500000)⟩, ⟨37, true, (6903/20000)⟩, ⟨34, true, (217227/500000)⟩, ⟨29, true, (349673/1000000)⟩, ⟨789, true, (21899/200000)⟩, ⟨479, true, (6287/50000)⟩, ⟨157, true, (148953/1000000)⟩, ⟨57, true, (10877/62500)⟩, ⟨247, true, (163791/1000000)⟩, ⟨678, true, (161681/1000000)⟩, ⟨167, true, (105327/1000000)⟩, ⟨367, true, (3183/20000)⟩, ⟨145, true, (21431/125000)⟩, ⟨256, true, (106759/1000000)⟩, ⟨357, true, (129623/1000000)⟩, ⟨279, true, (35327/250000)⟩, ⟨259, true, (67217/500000)⟩, ⟨59, true, (109081/1000000)⟩, ⟨489, true, (126671/1000000)⟩, ⟨149, true, (1827/12500)⟩, ⟨589, true, (108229/1000000)⟩, ⟨138, true, (10637/100000)⟩, ⟨69, true, (163673/1000000)⟩, ⟨15, true, (56563/500000)⟩, ⟨456, true, (8597/25000)⟩, ⟨139, true, (176681/500000)⟩, ⟨129, true, (86073/250000)⟩, ⟨48, true, (429501/1000000)⟩, ⟨37, false, (130697/250000)⟩, ⟨79, true, (111771/500000)⟩, ⟨579, true, (24287/250000)⟩, ⟨179, true, (83681/500000)⟩, ⟨27, false, (91531/200000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 46, 48, 54, 56, 58, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [43, 78, 85, 96, 86, 37, 42], ⟨169, true, (19897/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 78, 34, 97, 19, 81, 42], ⟨567, true, (107281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [41, 24, 87, 94, 36, 75, 19], ⟨156, true, (44297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [64, 7, 36, 95, 41, 78, 32], ⟨468, true, (125479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [65, 74, 44, 16, 68, 67], ⟨27, false, (457433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [66, 75, 45, 17, 49, 62], ⟨78, false, (519743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [67, 76, 46, 18, 20, 60], ⟨279, false, (160583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [68, 77, 47, 19, 95, 52, 38], ⟨578, true, (84089/500000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (84089/500000)⟩, ⟨279, false, (160583/500000)⟩, ⟨78, false, (519743/1000000)⟩, ⟨27, false, (457433/1000000)⟩, ⟨468, true, (125479/500000)⟩, ⟨156, true, (44297/250000)⟩, ⟨567, true, (107281/1000000)⟩, ⟨169, true, (19897/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 0, 17, 26, 70, 53], ⟨357, false, (335351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [67, 1, 18, 27, 67], ⟨578, false, (177391/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 30, 94, 95, 28, 98], ⟨56, true, (3883/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [5, 31, 95, 96, 51, 94], ⟨69, true, (8209/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 32, 96, 97, 74, 3, 57], ⟨356, false, (15133/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [7, 33, 97, 98, 74, 24, 59], ⟨369, false, (142271/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [8, 34, 98, 99, 72, 4], ⟨568, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 18, 3, 99, 113, 97, 23], ⟨236, true, (66449/500000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (66449/500000)⟩, ⟨568, false, (626307/1000000)⟩, ⟨369, false, (142271/250000)⟩, ⟨356, false, (15133/25000)⟩, ⟨69, true, (8209/50000)⟩, ⟨56, true, (3883/25000)⟩, ⟨578, false, (177391/500000)⟩, ⟨357, false, (335351/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 31, 56, 25, 114, 98, 24], ⟨237, true, (242161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,9, true⟩, [74, 32, 57, 26, 78, 63], ⟨379, false, (266241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 43, 98, 1, 55, 54, 83], ⟨179, true, (33683/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [74, 44, 99, 2, 96, 23, 19], ⟨679, true, (16697/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 87, 26, 39, 47, 88, 85], ⟨579, true, (24349/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 20, 98, 100, 102, 28], ⟨246, true, (18361/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 21, 99, 101, 104, 54, 68], ⟨368, true, (96697/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [72, 22, 100, 102, 75, 53], ⟨146, false, (141623/250000)⟩⟩]
def state51 : List Endpoint := [⟨146, false, (141623/250000)⟩, ⟨368, true, (96697/1000000)⟩, ⟨246, true, (18361/100000)⟩, ⟨579, true, (24349/250000)⟩, ⟨679, true, (16697/125000)⟩, ⟨179, true, (33683/200000)⟩, ⟨379, false, (266241/1000000)⟩, ⟨237, true, (242161/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 22, 46, 49, 115, 52, 12], ⟨79, true, (44909/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 95, 47, 26, 60, 93], ⟨457, true, (72483/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 47, 92, 93, 101, 58, 3], ⟨378, true, (95801/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 47, 19, 25, 14, 72], ⟨357, false, (10269/31250)⟩⟩, ⟨.polynomial 58, [124, 118, 6], ⟨24, true, (36961/100000)⟩⟩, ⟨.polynomial 59, [125, 18, 53], ⟨25, true, (355079/1000000)⟩⟩, ⟨.polynomial 0, [126, 18, 107], ⟨29, true, (17509/50000)⟩⟩, ⟨.polynomial 61, [92, 6, 101], ⟨37, false, (104357/200000)⟩⟩]
def state52 : List Endpoint := [⟨37, false, (104357/200000)⟩, ⟨29, true, (17509/50000)⟩, ⟨25, true, (355079/1000000)⟩, ⟨24, true, (36961/100000)⟩, ⟨357, false, (10269/31250)⟩, ⟨378, true, (95801/1000000)⟩, ⟨457, true, (72483/500000)⟩, ⟨79, true, (44909/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨37, false, (104357/200000)⟩, ⟨29, true, (17509/50000)⟩, ⟨25, true, (355079/1000000)⟩, ⟨24, true, (36961/100000)⟩, ⟨357, false, (10269/31250)⟩, ⟨378, true, (95801/1000000)⟩, ⟨457, true, (72483/500000)⟩, ⟨79, true, (44909/200000)⟩, ⟨368, true, (96697/1000000)⟩, ⟨579, true, (24349/250000)⟩, ⟨679, true, (16697/125000)⟩, ⟨179, true, (33683/200000)⟩, ⟨379, false, (266241/1000000)⟩, ⟨237, true, (242161/1000000)⟩, ⟨236, true, (66449/500000)⟩, ⟨369, false, (142271/250000)⟩, ⟨356, false, (15133/25000)⟩, ⟨56, true, (3883/25000)⟩, ⟨279, false, (160583/500000)⟩, ⟨78, false, (519743/1000000)⟩, ⟨27, false, (457433/1000000)⟩, ⟨468, true, (125479/500000)⟩, ⟨156, true, (44297/250000)⟩, ⟨567, true, (107281/1000000)⟩, ⟨169, true, (19897/125000)⟩, ⟨345, true, (139727/1000000)⟩, ⟨28, true, (136813/1000000)⟩, ⟨289, true, (493283/1000000)⟩, ⟨127, true, (291327/1000000)⟩, ⟨249, true, (430839/1000000)⟩, ⟨78, true, (347681/1000000)⟩, ⟨14, true, (164303/500000)⟩, ⟨37, true, (6903/20000)⟩, ⟨34, true, (217227/500000)⟩, ⟨789, true, (21899/200000)⟩, ⟨479, true, (6287/50000)⟩, ⟨57, true, (10877/62500)⟩, ⟨247, true, (163791/1000000)⟩, ⟨367, true, (3183/20000)⟩, ⟨145, true, (21431/125000)⟩, ⟨256, true, (106759/1000000)⟩, ⟨279, true, (35327/250000)⟩, ⟨59, true, (109081/1000000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 25, 26, 27, 28, 29, 30, 31, 33, 34, 37, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 54, 55, 56, 58, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 62, [88, 36, 6], ⟨45, true, (205999/500000)⟩⟩, ⟨.polynomial 64, [90, 84, 22], ⟨48, true, (218479/500000)⟩⟩, ⟨.polynomial 65, [90, 9, 37], ⟨49, true, (88657/200000)⟩⟩, ⟨.polynomial 66, [17, 81, 74], ⟨123, true, (159449/500000)⟩⟩, ⟨.polynomial 67, [17, 45, 73], ⟨239, true, (476469/1000000)⟩⟩, ⟨.polynomial 68, [45, 83, 27], ⟨125, true, (376947/1000000)⟩⟩, ⟨.polynomial 70, [84, 82, 30], ⟨129, true, (43147/125000)⟩⟩, ⟨.polynomial 72, [77, 76, 18], ⟨139, true, (70883/200000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (70883/200000)⟩, ⟨129, true, (43147/125000)⟩, ⟨125, true, (376947/1000000)⟩, ⟨239, true, (476469/1000000)⟩, ⟨123, true, (159449/500000)⟩, ⟨49, true, (88657/200000)⟩, ⟨48, true, (218479/500000)⟩, ⟨45, true, (205999/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 89, [46, 77, 18], ⟨369, true, (192863/500000)⟩⟩, ⟨.polynomial 73, [15, 74, 32], ⟨456, true, (345247/1000000)⟩⟩, ⟨.polynomial 2, [103, 95, 102, 52, 70], ⟨15, true, (28289/250000)⟩⟩, ⟨.polynomial 96, [95, 93, 94, 18, 30], ⟨69, true, (164359/1000000)⟩⟩, ⟨.polynomial 7, [8, 86, 93, 87, 67], ⟨138, true, (106573/1000000)⟩⟩, ⟨.polynomial 8, [106, 80, 55, 38, 72], ⟨359, true, (28907/250000)⟩⟩, ⟨.polynomial 9, [101, 81, 56, 82, 73], ⟨589, true, (108241/1000000)⟩⟩, ⟨.polynomial 10, [95, 79, 8, 54, 64], ⟨149, true, (74219/500000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (74219/500000)⟩, ⟨589, true, (108241/1000000)⟩, ⟨359, true, (28907/250000)⟩, ⟨138, true, (106573/1000000)⟩, ⟨69, true, (164359/1000000)⟩, ⟨15, true, (28289/250000)⟩, ⟨456, true, (345247/1000000)⟩, ⟨369, true, (192863/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 13, [14, 1, 98, 84, 73], ⟨489, true, (127597/1000000)⟩⟩, ⟨.polynomial 14, [107, 81, 102, 3, 64], ⟨59, true, (109123/1000000)⟩⟩, ⟨.polynomial 15, [47, 82, 11, 85, 64], ⟨259, true, (27187/200000)⟩⟩, ⟨.polynomial 97, [98, 101, 28, 45, 0, 49, 76], ⟨279, true, (3569/25000)⟩⟩, ⟨.polynomial 19, [29, 63, 89, 107, 6, 50, 76], ⟨357, true, (130431/1000000)⟩⟩, ⟨.polynomial 22, [52, 100, 87, 23, 109, 15, 73], ⟨17, true, (71477/500000)⟩⟩, ⟨.polynomial 23, [115, 98, 8, 117, 4, 36, 82], ⟨256, true, (106987/1000000)⟩⟩, ⟨.polynomial 92, [87, 60, 7, 102, 90, 51, 41], ⟨145, true, (174771/1000000)⟩⟩]
def state55 : List Endpoint := [⟨145, true, (174771/1000000)⟩, ⟨256, true, (106987/1000000)⟩, ⟨17, true, (71477/500000)⟩, ⟨357, true, (130431/1000000)⟩, ⟨279, true, (3569/25000)⟩, ⟨259, true, (27187/200000)⟩, ⟨59, true, (109123/1000000)⟩, ⟨489, true, (127597/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 26, [115, 4, 108, 19, 56, 100, 86], ⟨367, true, (161691/1000000)⟩⟩, ⟨.polynomial 93, [111, 5, 109, 18, 3, 101, 87], ⟨167, true, (105777/1000000)⟩⟩, ⟨.polynomial 27, [110, 53, 56, 102, 109, 6, 88], ⟨678, true, (82467/500000)⟩⟩, ⟨.polynomial 99, [25, 18, 10, 118, 24, 35, 83], ⟨346, true, (127369/500000)⟩⟩, ⟨.polynomial 28, [31, 97, 116, 23, 122, 101, 88], ⟨247, true, (82511/500000)⟩⟩, ⟨.polynomial 98, [46, 98, 52, 119, 113, 15, 44], ⟨57, true, (43777/250000)⟩⟩, ⟨.polynomial 32, [110, 39, 14, 109, 23, 36, 80], ⟨157, true, (37489/250000)⟩⟩, ⟨.polynomial 82, [128, 65, 26, 61, 32, 36, 91], ⟨278, true, (3898/15625)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (3898/15625)⟩, ⟨157, true, (37489/250000)⟩, ⟨57, true, (43777/250000)⟩, ⟨247, true, (82511/500000)⟩, ⟨346, true, (127369/500000)⟩, ⟨678, true, (82467/500000)⟩, ⟨167, true, (105777/1000000)⟩, ⟨367, true, (161691/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨278, true, (3898/15625)⟩, ⟨157, true, (37489/250000)⟩, ⟨57, true, (43777/250000)⟩, ⟨247, true, (82511/500000)⟩, ⟨346, true, (127369/500000)⟩, ⟨678, true, (82467/500000)⟩, ⟨167, true, (105777/1000000)⟩, ⟨367, true, (161691/1000000)⟩, ⟨145, true, (174771/1000000)⟩, ⟨256, true, (106987/1000000)⟩, ⟨17, true, (71477/500000)⟩, ⟨357, true, (130431/1000000)⟩, ⟨279, true, (3569/25000)⟩, ⟨259, true, (27187/200000)⟩, ⟨59, true, (109123/1000000)⟩, ⟨489, true, (127597/1000000)⟩, ⟨149, true, (74219/500000)⟩, ⟨589, true, (108241/1000000)⟩, ⟨138, true, (106573/1000000)⟩, ⟨69, true, (164359/1000000)⟩, ⟨15, true, (28289/250000)⟩, ⟨456, true, (345247/1000000)⟩, ⟨139, true, (70883/200000)⟩, ⟨129, true, (43147/125000)⟩, ⟨48, true, (218479/500000)⟩, ⟨45, true, (205999/500000)⟩, ⟨37, false, (104357/200000)⟩, ⟨357, false, (10269/31250)⟩, ⟨79, true, (44909/200000)⟩, ⟨579, true, (24349/250000)⟩, ⟨679, true, (16697/125000)⟩, ⟨179, true, (33683/200000)⟩, ⟨379, false, (266241/1000000)⟩, ⟨237, true, (242161/1000000)⟩, ⟨356, false, (15133/25000)⟩, ⟨78, false, (519743/1000000)⟩, ⟨27, false, (457433/1000000)⟩, ⟨345, true, (139727/1000000)⟩, ⟨34, true, (217227/500000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨389, true, (102283/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 30, 31, 32, 36, 39, 41, 42, 43, 44, 45, 48, 51, 52, 57, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 83, [38, 29, 37, 28, 25, 65, 57], ⟨479, true, (127787/1000000)⟩⟩, ⟨.polynomial 35, [41, 29, 84, 66, 40, 30, 58], ⟨789, true, (21927/200000)⟩⟩, ⟨.polynomial 36, [93, 21, 74], ⟨29, true, (350359/1000000)⟩⟩, ⟨.polynomial 95, [90, 88, 7], ⟨34, true, (220369/500000)⟩⟩, ⟨.polynomial 37, [91, 84, 11], ⟨37, true, (347691/1000000)⟩⟩, ⟨.polynomial 39, [89, 15, 67], ⟨14, true, (164477/500000)⟩⟩, ⟨.polynomial 42, [86, 85, 11], ⟨78, true, (175467/500000)⟩⟩, ⟨.polynomial 44, [40, 19, 72], ⟨239, true, (477921/1000000)⟩⟩]
def state57 : List Endpoint := [⟨239, true, (477921/1000000)⟩, ⟨78, true, (175467/500000)⟩, ⟨14, true, (164477/500000)⟩, ⟨37, true, (347691/1000000)⟩, ⟨34, true, (220369/500000)⟩, ⟨29, true, (350359/1000000)⟩, ⟨789, true, (21927/200000)⟩, ⟨479, true, (127787/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 45, [11, 20, 7], ⟨249, true, (435569/1000000)⟩⟩, ⟨.polynomial 84, [83, 82, 15], ⟨127, true, (291777/1000000)⟩⟩, ⟨.polynomial 49, [10, 22, 8], ⟨289, true, (501867/1000000)⟩⟩, ⟨.polynomial 51, [18, 76, 41], ⟨369, true, (388267/1000000)⟩⟩, ⟨.polynomial 52, [17, 42, 10], ⟨689, true, (81629/200000)⟩⟩, ⟨.polynomial 54, [103, 48], ⟨28, true, (137251/1000000)⟩⟩, ⟨.polynomial 87, [35, 48], ⟨345, true, (881/6250)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [51, 88, 95, 106, 29, 28, 44], ⟨569, true, (21523/200000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (21523/200000)⟩, ⟨345, true, (881/6250)⟩, ⟨28, true, (137251/1000000)⟩, ⟨689, true, (81629/200000)⟩, ⟨369, true, (388267/1000000)⟩, ⟨289, true, (501867/1000000)⟩, ⟨127, true, (291777/1000000)⟩, ⟨249, true, (435569/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [52, 89, 96, 107, 97, 39, 47], ⟨169, true, (79801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 89, 36, 108, 19, 92, 46], ⟨567, true, (107503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [44, 25, 98, 105, 38, 86, 19], ⟨156, true, (177509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [75, 7, 38, 106, 43, 89, 34], ⟨468, true, (51189/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [76, 85, 48, 15, 79, 78], ⟨27, false, (57159/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [77, 86, 49, 16, 60, 73], ⟨78, false, (259289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [78, 87, 50, 17, 19, 71], ⟨279, false, (318811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [79, 88, 51, 18, 106, 63, 40], ⟨578, true, (84107/500000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (84107/500000)⟩, ⟨279, false, (318811/1000000)⟩, ⟨78, false, (259289/500000)⟩, ⟨27, false, (57159/125000)⟩, ⟨468, true, (51189/200000)⟩, ⟨156, true, (177509/1000000)⟩, ⟨567, true, (107503/1000000)⟩, ⟨169, true, (79801/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [77, 0, 17, 26, 77], ⟨578, false, (350453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [3, 30, 104, 105, 27, 108], ⟨56, true, (77931/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [4, 31, 105, 106, 54, 104], ⟨69, true, (20591/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 32, 106, 107, 84, 54, 67], ⟨356, false, (603501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 33, 107, 108, 84, 60, 69], ⟨369, false, (567689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [7, 34, 108, 109, 82, 4], ⟨568, false, (624969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 17, 3, 109, 123, 107, 22], ⟨236, true, (133841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [83, 29, 59, 24, 124, 108, 23], ⟨237, true, (61779/250000)⟩⟩]
def state60 : List Endpoint := [⟨237, true, (61779/250000)⟩, ⟨236, true, (133841/1000000)⟩, ⟨568, false, (624969/1000000)⟩, ⟨369, false, (567689/1000000)⟩, ⟨356, false, (603501/1000000)⟩, ⟨69, true, (20591/125000)⟩, ⟨56, true, (77931/500000)⟩, ⟨578, false, (350453/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 3,9, true⟩, [84, 30, 60, 25, 88, 73], ⟨379, false, (262049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [83, 44, 108, 1, 56, 55, 93], ⟨179, true, (21121/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [84, 45, 109, 2, 106, 22, 18], ⟨679, true, (16783/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [82, 97, 25, 38, 48, 98, 95], ⟨579, true, (19511/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [80, 19, 108, 110, 112, 27], ⟨246, true, (92191/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [81, 20, 109, 111, 114, 55, 78], ⟨368, true, (9673/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [82, 21, 110, 112, 85, 54], ⟨146, false, (14153/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 21, 46, 50, 125, 53, 12], ⟨79, true, (112663/500000)⟩⟩]
def state61 : List Endpoint := [⟨79, true, (112663/500000)⟩, ⟨146, false, (14153/25000)⟩, ⟨368, true, (9673/100000)⟩, ⟨246, true, (92191/500000)⟩, ⟨579, true, (19511/200000)⟩, ⟨679, true, (16783/125000)⟩, ⟨179, true, (21121/125000)⟩, ⟨379, false, (262049/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨79, true, (112663/500000)⟩, ⟨146, false, (14153/25000)⟩, ⟨368, true, (9673/100000)⟩, ⟨246, true, (92191/500000)⟩, ⟨579, true, (19511/200000)⟩, ⟨679, true, (16783/125000)⟩, ⟨179, true, (21121/125000)⟩, ⟨379, false, (262049/1000000)⟩, ⟨237, true, (61779/250000)⟩, ⟨236, true, (133841/1000000)⟩, ⟨568, false, (624969/1000000)⟩, ⟨369, false, (567689/1000000)⟩, ⟨356, false, (603501/1000000)⟩, ⟨69, true, (20591/125000)⟩, ⟨56, true, (77931/500000)⟩, ⟨578, true, (84107/500000)⟩, ⟨279, false, (318811/1000000)⟩, ⟨78, false, (259289/500000)⟩, ⟨27, false, (57159/125000)⟩, ⟨468, true, (51189/200000)⟩, ⟨156, true, (177509/1000000)⟩, ⟨567, true, (107503/1000000)⟩, ⟨169, true, (79801/500000)⟩, ⟨345, true, (881/6250)⟩, ⟨28, true, (137251/1000000)⟩, ⟨289, true, (501867/1000000)⟩, ⟨127, true, (291777/1000000)⟩, ⟨249, true, (435569/1000000)⟩, ⟨78, true, (175467/500000)⟩, ⟨14, true, (164477/500000)⟩, ⟨37, true, (347691/1000000)⟩, ⟨34, true, (220369/500000)⟩, ⟨789, true, (21927/200000)⟩, ⟨479, true, (127787/1000000)⟩, ⟨57, true, (43777/250000)⟩, ⟨247, true, (82511/500000)⟩, ⟨678, true, (82467/500000)⟩, ⟨167, true, (105777/1000000)⟩, ⟨367, true, (161691/1000000)⟩, ⟨145, true, (174771/1000000)⟩, ⟨256, true, (106987/1000000)⟩, ⟨279, true, (3569/25000)⟩, ⟨59, true, (109123/1000000)⟩, ⟨489, true, (127597/1000000)⟩, ⟨138, true, (106573/1000000)⟩, ⟨456, true, (345247/1000000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨358, true, (97861/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 30, 31, 33, 34, 35, 36, 38, 39, 42, 43, 45, 46, 47, 48, 49, 52, 54, 55, 58, 61, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 71, 38, 23, 45, 69], ⟨457, true, (72833/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 38, 68, 69, 77, 45, 3], ⟨378, true, (47921/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 38, 17, 23, 14, 49], ⟨357, false, (323589/1000000)⟩⟩, ⟨.polynomial 58, [99, 93, 6], ⟨24, true, (185191/500000)⟩⟩, ⟨.polynomial 59, [100, 18, 44], ⟨25, true, (355849/1000000)⟩⟩, ⟨.polynomial 0, [101, 18, 83], ⟨29, true, (43841/125000)⟩⟩, ⟨.polynomial 61, [68, 6, 77], ⟨37, false, (130251/250000)⟩⟩, ⟨.polynomial 62, [96, 41, 6], ⟨45, true, (206887/500000)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (206887/500000)⟩, ⟨37, false, (130251/250000)⟩, ⟨29, true, (43841/125000)⟩, ⟨25, true, (355849/1000000)⟩, ⟨24, true, (185191/500000)⟩, ⟨357, false, (323589/1000000)⟩, ⟨378, true, (47921/500000)⟩, ⟨457, true, (72833/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 64, [98, 93, 27], ⟨48, true, (88389/200000)⟩⟩, ⟨.polynomial 65, [98, 9, 42], ⟨49, true, (446113/1000000)⟩⟩, ⟨.polynomial 100, [44, 38, 25], ⟨58, true, (43391/62500)⟩⟩, ⟨.polynomial 66, [20, 91, 84], ⟨123, true, (319841/1000000)⟩⟩, ⟨.polynomial 67, [20, 53, 83], ⟨239, true, (120719/250000)⟩⟩, ⟨.polynomial 68, [53, 93, 33], ⟨125, true, (47187/125000)⟩⟩, ⟨.polynomial 70, [94, 92, 36], ⟨129, true, (172801/500000)⟩⟩, ⟨.polynomial 72, [87, 86, 21], ⟨139, true, (44371/125000)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (44371/125000)⟩, ⟨129, true, (172801/500000)⟩, ⟨125, true, (47187/125000)⟩, ⟨239, true, (120719/250000)⟩, ⟨123, true, (319841/1000000)⟩, ⟨58, true, (43391/62500)⟩, ⟨49, true, (446113/1000000)⟩, ⟨48, true, (88389/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 89, [54, 87, 21], ⟨369, true, (77791/200000)⟩⟩, ⟨.polynomial 73, [16, 84, 38], ⟨456, true, (346169/1000000)⟩⟩, ⟨.polynomial 2, [112, 105, 111, 60, 80], ⟨15, true, (11317/100000)⟩⟩, ⟨.polynomial 101, [53, 104, 8, 105, 36], ⟨56, true, (38977/250000)⟩⟩, ⟨.polynomial 96, [106, 104, 105, 20, 37], ⟨69, true, (41217/250000)⟩⟩, ⟨.polynomial 7, [9, 97, 104, 98, 78], ⟨138, true, (53353/500000)⟩⟩, ⟨.polynomial 8, [116, 91, 64, 45, 83], ⟨359, true, (115831/1000000)⟩⟩, ⟨.polynomial 9, [12, 92, 65, 93, 84], ⟨589, true, (108281/1000000)⟩⟩]
def state64 : List Endpoint := [⟨589, true, (108281/1000000)⟩, ⟨359, true, (115831/1000000)⟩, ⟨138, true, (53353/500000)⟩, ⟨69, true, (41217/250000)⟩, ⟨56, true, (38977/250000)⟩, ⟨15, true, (11317/100000)⟩, ⟨456, true, (346169/1000000)⟩, ⟨369, true, (77791/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 10, [106, 90, 9, 63, 75], ⟨149, true, (9369/62500)⟩⟩, ⟨.polynomial 12, [71, 95, 14, 101, 85], ⟨358, true, (24473/250000)⟩⟩, ⟨.polynomial 102, [72, 69, 110, 102, 86], ⟨389, true, (102379/1000000)⟩⟩, ⟨.polynomial 13, [18, 3, 111, 97, 86], ⟨489, true, (128233/1000000)⟩⟩, ⟨.polynomial 14, [119, 94, 115, 5, 77], ⟨59, true, (109151/1000000)⟩⟩, ⟨.polynomial 15, [56, 95, 14, 98, 77], ⟨259, true, (68419/500000)⟩⟩, ⟨.polynomial 97, [111, 114, 34, 54, 0, 58, 89], ⟨279, true, (1437/10000)⟩⟩, ⟨.polynomial 19, [35, 77, 102, 20, 8, 59, 89], ⟨357, true, (65493/500000)⟩⟩]
def state65 : List Endpoint := [⟨357, true, (65493/500000)⟩, ⟨279, true, (1437/10000)⟩, ⟨259, true, (68419/500000)⟩, ⟨59, true, (109151/1000000)⟩, ⟨489, true, (128233/1000000)⟩, ⟨389, true, (102379/1000000)⟩, ⟨358, true, (24473/250000)⟩, ⟨149, true, (9369/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 22, [61, 113, 100, 27, 121, 18, 86], ⟨17, true, (143179/1000000)⟩⟩, ⟨.polynomial 23, [127, 111, 10, 129, 4, 42, 95], ⟨256, true, (1674/15625)⟩⟩, ⟨.polynomial 92, [100, 69, 9, 115, 103, 60, 50], ⟨145, true, (8849/50000)⟩⟩, ⟨.polynomial 26, [127, 4, 121, 22, 65, 113, 99], ⟨367, true, (40837/250000)⟩⟩, ⟨.polynomial 93, [124, 5, 122, 21, 3, 114, 100], ⟨167, true, (106043/1000000)⟩⟩, ⟨.polynomial 27, [123, 62, 65, 115, 122, 6, 101], ⟨678, true, (41769/250000)⟩⟩, ⟨.polynomial 99, [29, 21, 10, 130, 28, 40, 96], ⟨346, true, (258957/1000000)⟩⟩, ⟨.polynomial 28, [35, 110, 128, 26, 134, 114, 101], ⟨247, true, (82909/500000)⟩⟩]
def state66 : List Endpoint := [⟨247, true, (82909/500000)⟩, ⟨346, true, (258957/1000000)⟩, ⟨678, true, (41769/250000)⟩, ⟨167, true, (106043/1000000)⟩, ⟨367, true, (40837/250000)⟩, ⟨145, true, (8849/50000)⟩, ⟨256, true, (1674/15625)⟩, ⟨17, true, (143179/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨247, true, (82909/500000)⟩, ⟨346, true, (258957/1000000)⟩, ⟨678, true, (41769/250000)⟩, ⟨167, true, (106043/1000000)⟩, ⟨367, true, (40837/250000)⟩, ⟨145, true, (8849/50000)⟩, ⟨256, true, (1674/15625)⟩, ⟨17, true, (143179/1000000)⟩, ⟨357, true, (65493/500000)⟩, ⟨279, true, (1437/10000)⟩, ⟨259, true, (68419/500000)⟩, ⟨59, true, (109151/1000000)⟩, ⟨489, true, (128233/1000000)⟩, ⟨389, true, (102379/1000000)⟩, ⟨358, true, (24473/250000)⟩, ⟨149, true, (9369/62500)⟩, ⟨589, true, (108281/1000000)⟩, ⟨359, true, (115831/1000000)⟩, ⟨138, true, (53353/500000)⟩, ⟨69, true, (41217/250000)⟩, ⟨56, true, (38977/250000)⟩, ⟨15, true, (11317/100000)⟩, ⟨456, true, (346169/1000000)⟩, ⟨139, true, (44371/125000)⟩, ⟨129, true, (172801/500000)⟩, ⟨239, true, (120719/250000)⟩, ⟨58, true, (43391/62500)⟩, ⟨48, true, (88389/200000)⟩, ⟨45, true, (206887/500000)⟩, ⟨37, false, (130251/250000)⟩, ⟨29, true, (43841/125000)⟩, ⟨357, false, (323589/1000000)⟩, ⟨378, true, (47921/500000)⟩, ⟨457, true, (72833/500000)⟩, ⟨79, true, (112663/500000)⟩, ⟨579, true, (19511/200000)⟩, ⟨679, true, (16783/125000)⟩, ⟨179, true, (21121/125000)⟩, ⟨379, false, (262049/1000000)⟩, ⟨237, true, (61779/250000)⟩, ⟨369, false, (567689/1000000)⟩, ⟨356, false, (603501/1000000)⟩, ⟨578, true, (84107/500000)⟩, ⟨78, false, (259289/500000)⟩, ⟨27, false, (57159/125000)⟩, ⟨567, true, (107503/1000000)⟩, ⟨345, true, (881/6250)⟩, ⟨78, true, (175467/500000)⟩, ⟨34, true, (220369/500000)⟩, ⟨789, true, (21927/200000)⟩, ⟨38, true, (98347/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 32, 33, 34, 37, 38, 39, 40, 44, 45, 46, 47, 48, 51, 52, 55, 57, 58, 61, 63, 68, 71, 72, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 98, [20, 74, 45, 94, 89, 17, 40], ⟨57, true, (175939/1000000)⟩⟩, ⟨.polynomial 32, [86, 36, 16, 85, 25, 34, 56], ⟨157, true, (18823/125000)⟩⟩, ⟨.polynomial 82, [103, 51, 27, 49, 32, 34, 67], ⟨278, true, (254093/1000000)⟩⟩, ⟨.polynomial 83, [51, 38, 49, 37, 31, 77, 69], ⟨479, true, (25839/200000)⟩⟩, ⟨.polynomial 35, [18, 38, 30, 78, 54, 39, 70], ⟨789, true, (4391/40000)⟩⟩, ⟨.polynomial 36, [104, 24, 86], ⟨29, true, (87717/250000)⟩⟩, ⟨.polynomial 95, [101, 99, 7], ⟨34, true, (444957/1000000)⟩⟩, ⟨.polynomial 37, [102, 96, 11], ⟨37, true, (87337/250000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (87337/250000)⟩, ⟨34, true, (444957/1000000)⟩, ⟨29, true, (87717/250000)⟩, ⟨789, true, (4391/40000)⟩, ⟨479, true, (25839/200000)⟩, ⟨278, true, (254093/1000000)⟩, ⟨157, true, (18823/125000)⟩, ⟨57, true, (175939/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 39, [100, 15, 79], ⟨14, true, (329179/1000000)⟩⟩, ⟨.polynomial 41, [8, 56, 51], ⟨58, true, (695087/1000000)⟩⟩, ⟨.polynomial 42, [99, 98, 12], ⟨78, true, (88269/250000)⟩⟩, ⟨.polynomial 44, [50, 20, 85], ⟨239, true, (60477/125000)⟩⟩, ⟨.polynomial 45, [12, 21, 8], ⟨249, true, (438713/1000000)⟩⟩, ⟨.polynomial 84, [96, 95, 16], ⟨127, true, (292043/1000000)⟩⟩, ⟨.polynomial 49, [11, 23, 9], ⟨289, true, (31723/62500)⟩⟩, ⟨.polynomial 51, [19, 89, 51], ⟨369, true, (97653/250000)⟩⟩]
def state68 : List Endpoint := [⟨369, true, (97653/250000)⟩, ⟨289, true, (31723/62500)⟩, ⟨127, true, (292043/1000000)⟩, ⟨249, true, (438713/1000000)⟩, ⟨239, true, (60477/125000)⟩, ⟨78, true, (88269/250000)⟩, ⟨58, true, (695087/1000000)⟩, ⟨14, true, (329179/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 52, [18, 52, 11], ⟨689, true, (82223/200000)⟩⟩, ⟨.polynomial 54, [115, 60], ⟨28, true, (137569/1000000)⟩⟩, ⟨.polynomial 87, [40, 59], ⟨345, true, (2218/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [63, 101, 108, 118, 30, 29, 54], ⟨569, true, (53951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [64, 102, 109, 119, 110, 44, 57], ⟨169, true, (9989/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [88, 102, 40, 120, 20, 105, 56], ⟨567, true, (107669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [51, 26, 111, 117, 43, 99, 20], ⟨156, true, (177727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [88, 7, 42, 118, 50, 102, 35], ⟨468, true, (259297/1000000)⟩⟩]
def state69 : List Endpoint := [⟨468, true, (259297/1000000)⟩, ⟨156, true, (177727/1000000)⟩, ⟨567, true, (107669/1000000)⟩, ⟨169, true, (9989/62500)⟩, ⟨569, true, (53951/500000)⟩, ⟨345, true, (2218/15625)⟩, ⟨28, true, (137569/1000000)⟩, ⟨689, true, (82223/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [89, 98, 58, 16, 92, 91], ⟨27, false, (457147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [90, 99, 59, 17, 75, 86], ⟨78, false, (517671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [91, 100, 60, 18, 20, 84], ⟨279, false, (79317/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [92, 101, 61, 19, 17, 41, 43], ⟨578, true, (84193/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [90, 0, 17, 27, 90], ⟨578, false, (8687/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [3, 31, 117, 118, 28, 19], ⟨56, true, (489/3125)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [4, 32, 118, 119, 64, 117], ⟨69, true, (165157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 33, 119, 120, 97, 62, 45], ⟨356, false, (120423/200000)⟩⟩]
def state70 : List Endpoint := [⟨356, false, (120423/200000)⟩, ⟨69, true, (165157/1000000)⟩, ⟨56, true, (489/3125)⟩, ⟨578, false, (8687/25000)⟩, ⟨578, true, (84193/500000)⟩, ⟨279, false, (79317/250000)⟩, ⟨78, false, (517671/1000000)⟩, ⟨27, false, (457147/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨356, false, (120423/200000)⟩, ⟨69, true, (165157/1000000)⟩, ⟨56, true, (489/3125)⟩, ⟨578, false, (8687/25000)⟩, ⟨578, true, (84193/500000)⟩, ⟨279, false, (79317/250000)⟩, ⟨78, false, (517671/1000000)⟩, ⟨27, false, (457147/1000000)⟩, ⟨468, true, (259297/1000000)⟩, ⟨156, true, (177727/1000000)⟩, ⟨567, true, (107669/1000000)⟩, ⟨169, true, (9989/62500)⟩, ⟨569, true, (53951/500000)⟩, ⟨345, true, (2218/15625)⟩, ⟨28, true, (137569/1000000)⟩, ⟨689, true, (82223/200000)⟩, ⟨369, true, (97653/250000)⟩, ⟨289, true, (31723/62500)⟩, ⟨127, true, (292043/1000000)⟩, ⟨249, true, (438713/1000000)⟩, ⟨239, true, (60477/125000)⟩, ⟨78, true, (88269/250000)⟩, ⟨14, true, (329179/1000000)⟩, ⟨37, true, (87337/250000)⟩, ⟨34, true, (444957/1000000)⟩, ⟨789, true, (4391/40000)⟩, ⟨479, true, (25839/200000)⟩, ⟨57, true, (175939/1000000)⟩, ⟨247, true, (82909/500000)⟩, ⟨678, true, (41769/250000)⟩, ⟨167, true, (106043/1000000)⟩, ⟨367, true, (40837/250000)⟩, ⟨145, true, (8849/50000)⟩, ⟨256, true, (1674/15625)⟩, ⟨357, true, (65493/500000)⟩, ⟨279, true, (1437/10000)⟩, ⟨259, true, (68419/500000)⟩, ⟨59, true, (109151/1000000)⟩, ⟨489, true, (128233/1000000)⟩, ⟨389, true, (102379/1000000)⟩, ⟨358, true, (24473/250000)⟩, ⟨149, true, (9369/62500)⟩, ⟨138, true, (53353/500000)⟩, ⟨456, true, (346169/1000000)⟩, ⟨139, true, (44371/125000)⟩, ⟨129, true, (172801/500000)⟩, ⟨79, true, (112663/500000)⟩, ⟨379, false, (262049/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 50, 54, 55, 56, 66, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 29, 85, 86, 62, 47, 39], ⟨369, false, (283221/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [7, 30, 86, 87, 60, 4], ⟨568, false, (311997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 17, 3, 87, 100, 85, 22], ⟨236, true, (134467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [61, 28, 49, 24, 101, 86, 23], ⟨237, true, (250431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,9, true⟩, [62, 29, 50, 25, 66, 43], ⟨379, false, (129567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 39, 86, 1, 50, 49, 71], ⟨179, true, (10581/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [62, 40, 87, 2, 84, 22, 18], ⟨679, true, (134713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 75, 25, 35, 43, 76, 73], ⟨579, true, (97651/1000000)⟩⟩]
def state71 : List Endpoint := [⟨579, true, (97651/1000000)⟩, ⟨679, true, (134713/1000000)⟩, ⟨179, true, (10581/62500)⟩, ⟨379, false, (129567/500000)⟩, ⟨237, true, (250431/1000000)⟩, ⟨236, true, (134467/1000000)⟩, ⟨568, false, (311997/500000)⟩, ⟨369, false, (283221/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 19, 86, 88, 90, 27], ⟨246, true, (36979/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 20, 87, 89, 92, 51, 48], ⟨368, true, (1512/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 21, 88, 90, 63, 51], ⟨146, false, (565881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 21, 42, 45, 102, 48, 12], ⟨79, true, (56479/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 83, 43, 25, 55, 81], ⟨457, true, (146207/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 43, 80, 81, 89, 55, 3], ⟨378, true, (95871/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 43, 18, 24, 14, 54], ⟨357, false, (320113/1000000)⟩⟩, ⟨.polynomial 58, [111, 105, 6], ⟨24, true, (74179/200000)⟩⟩]
def state72 : List Endpoint := [⟨24, true, (74179/200000)⟩, ⟨357, false, (320113/1000000)⟩, ⟨378, true, (95871/1000000)⟩, ⟨457, true, (146207/1000000)⟩, ⟨79, true, (56479/250000)⟩, ⟨146, false, (565881/1000000)⟩, ⟨368, true, (1512/15625)⟩, ⟨246, true, (36979/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [112, 18, 49], ⟨25, true, (44577/125000)⟩⟩, ⟨.polynomial 0, [113, 18, 95], ⟨29, true, (351157/1000000)⟩⟩, ⟨.polynomial 61, [80, 6, 89], ⟨37, false, (260207/500000)⟩⟩, ⟨.polynomial 62, [108, 46, 6], ⟨45, true, (207573/500000)⟩⟩, ⟨.polynomial 64, [110, 105, 28], ⟨48, true, (445297/1000000)⟩⟩, ⟨.polynomial 65, [110, 9, 47], ⟨49, true, (448111/1000000)⟩⟩, ⟨.polynomial 100, [49, 43, 26], ⟨58, true, (697401/1000000)⟩⟩, ⟨.polynomial 66, [20, 103, 96], ⟨123, true, (320467/1000000)⟩⟩]
def state73 : List Endpoint := [⟨123, true, (320467/1000000)⟩, ⟨58, true, (697401/1000000)⟩, ⟨49, true, (448111/1000000)⟩, ⟨48, true, (445297/1000000)⟩, ⟨45, true, (207573/500000)⟩, ⟨37, false, (260207/500000)⟩, ⟨29, true, (351157/1000000)⟩, ⟨25, true, (44577/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 67, [20, 59, 95], ⟨239, true, (487131/1000000)⟩⟩, ⟨.polynomial 68, [58, 105, 34], ⟨125, true, (377863/1000000)⟩⟩, ⟨.polynomial 70, [106, 104, 37], ⟨129, true, (10807/31250)⟩⟩, ⟨.polynomial 72, [99, 98, 21], ⟨139, true, (11103/31250)⟩⟩, ⟨.polynomial 89, [59, 99, 21], ⟨369, true, (391061/1000000)⟩⟩, ⟨.polynomial 73, [16, 96, 39], ⟨456, true, (86719/250000)⟩⟩, ⟨.polynomial 2, [124, 117, 123, 67, 92], ⟨15, true, (113179/1000000)⟩⟩, ⟨.polynomial 101, [58, 116, 8, 117, 37], ⟨56, true, (4903/31250)⟩⟩]
def state74 : List Endpoint := [⟨56, true, (4903/31250)⟩, ⟨15, true, (113179/1000000)⟩, ⟨456, true, (86719/250000)⟩, ⟨369, true, (391061/1000000)⟩, ⟨139, true, (11103/31250)⟩, ⟨129, true, (10807/31250)⟩, ⟨125, true, (377863/1000000)⟩, ⟨239, true, (487131/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 96, [118, 116, 117, 20, 38], ⟨69, true, (165263/1000000)⟩⟩, ⟨.polynomial 75, [131, 72, 124, 116, 88], ⟨38, true, (98359/1000000)⟩⟩, ⟨.polynomial 7, [10, 110, 117, 111, 91], ⟨138, true, (53397/500000)⟩⟩, ⟨.polynomial 8, [129, 104, 72, 48, 96], ⟨359, true, (57997/500000)⟩⟩, ⟨.polynomial 9, [13, 105, 73, 106, 97], ⟨589, true, (108709/1000000)⟩⟩, ⟨.polynomial 10, [119, 103, 10, 69, 88], ⟨149, true, (150867/1000000)⟩⟩, ⟨.polynomial 12, [4, 108, 15, 114, 98], ⟨358, true, (49141/500000)⟩⟩, ⟨.polynomial 102, [5, 77, 123, 115, 99], ⟨389, true, (1601/15625)⟩⟩]
def state75 : List Endpoint := [⟨389, true, (1601/15625)⟩, ⟨358, true, (49141/500000)⟩, ⟨149, true, (150867/1000000)⟩, ⟨589, true, (108709/1000000)⟩, ⟨359, true, (57997/500000)⟩, ⟨138, true, (53397/500000)⟩, ⟨38, true, (98359/1000000)⟩, ⟨69, true, (165263/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨389, true, (1601/15625)⟩, ⟨358, true, (49141/500000)⟩, ⟨149, true, (150867/1000000)⟩, ⟨589, true, (108709/1000000)⟩, ⟨359, true, (57997/500000)⟩, ⟨138, true, (53397/500000)⟩, ⟨38, true, (98359/1000000)⟩, ⟨69, true, (165263/1000000)⟩, ⟨56, true, (4903/31250)⟩, ⟨15, true, (113179/1000000)⟩, ⟨456, true, (86719/250000)⟩, ⟨369, true, (391061/1000000)⟩, ⟨139, true, (11103/31250)⟩, ⟨129, true, (10807/31250)⟩, ⟨125, true, (377863/1000000)⟩, ⟨239, true, (487131/1000000)⟩, ⟨58, true, (697401/1000000)⟩, ⟨49, true, (448111/1000000)⟩, ⟨48, true, (445297/1000000)⟩, ⟨45, true, (207573/500000)⟩, ⟨37, false, (260207/500000)⟩, ⟨29, true, (351157/1000000)⟩, ⟨25, true, (44577/125000)⟩, ⟨24, true, (74179/200000)⟩, ⟨357, false, (320113/1000000)⟩, ⟨378, true, (95871/1000000)⟩, ⟨457, true, (146207/1000000)⟩, ⟨79, true, (56479/250000)⟩, ⟨368, true, (1512/15625)⟩, ⟨579, true, (97651/1000000)⟩, ⟨679, true, (134713/1000000)⟩, ⟨179, true, (10581/62500)⟩, ⟨379, false, (129567/500000)⟩, ⟨237, true, (250431/1000000)⟩, ⟨236, true, (134467/1000000)⟩, ⟨369, false, (283221/500000)⟩, ⟨356, false, (120423/200000)⟩, ⟨578, true, (84193/500000)⟩, ⟨279, false, (79317/250000)⟩, ⟨78, false, (517671/1000000)⟩, ⟨27, false, (457147/1000000)⟩, ⟨567, true, (107669/1000000)⟩, ⟨345, true, (2218/15625)⟩, ⟨28, true, (137569/1000000)⟩, ⟨289, true, (31723/62500)⟩, ⟨127, true, (292043/1000000)⟩, ⟨249, true, (438713/1000000)⟩, ⟨78, true, (88269/250000)⟩, ⟨14, true, (329179/1000000)⟩, ⟨37, true, (87337/250000)⟩, ⟨34, true, (444957/1000000)⟩, ⟨789, true, (4391/40000)⟩, ⟨247, true, (82909/500000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 39, 40, 44, 45, 46, 47, 50, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 68, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 13, [18, 3, 86, 74, 63], ⟨489, true, (25773/200000)⟩⟩, ⟨.polynomial 14, [94, 71, 90, 5, 55], ⟨59, true, (109173/1000000)⟩⟩, ⟨.polynomial 15, [48, 72, 15, 75, 55], ⟨259, true, (137427/1000000)⟩⟩, ⟨.polynomial 97, [86, 89, 32, 46, 0, 50, 66], ⟨279, true, (72161/500000)⟩⟩, ⟨.polynomial 19, [33, 10, 79, 20, 8, 51, 66], ⟨357, true, (131681/1000000)⟩⟩, ⟨.polynomial 22, [53, 88, 77, 27, 96, 19, 64], ⟨17, true, (71681/500000)⟩⟩, ⟨.polynomial 23, [102, 86, 10, 104, 4, 40, 72], ⟨256, true, (107239/1000000)⟩⟩, ⟨.polynomial 92, [77, 59, 9, 90, 80, 52, 45], ⟨145, true, (89217/500000)⟩⟩]
def state76 : List Endpoint := [⟨145, true, (89217/500000)⟩, ⟨256, true, (107239/1000000)⟩, ⟨17, true, (71681/500000)⟩, ⟨357, true, (131681/1000000)⟩, ⟨279, true, (72161/500000)⟩, ⟨259, true, (137427/1000000)⟩, ⟨59, true, (109173/1000000)⟩, ⟨489, true, (25773/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 26, [102, 4, 96, 23, 57, 88, 76], ⟨367, true, (41111/250000)⟩⟩, ⟨.polynomial 93, [99, 5, 97, 22, 3, 89, 77], ⟨167, true, (13277/125000)⟩⟩, ⟨.polynomial 27, [98, 54, 57, 90, 97, 6, 78], ⟨678, true, (10531/62500)⟩⟩, ⟨.polynomial 99, [29, 22, 10, 105, 28, 39, 73], ⟨346, true, (130911/500000)⟩⟩, ⟨.polynomial 28, [35, 87, 103, 27, 109, 90, 78], ⟨247, true, (83173/500000)⟩⟩, ⟨.polynomial 98, [21, 88, 54, 106, 101, 17, 48], ⟨57, true, (88359/500000)⟩⟩, ⟨.polynomial 32, [98, 43, 16, 97, 27, 40, 71], ⟨157, true, (151013/1000000)⟩⟩, ⟨.polynomial 82, [115, 66, 30, 62, 36, 40, 81], ⟨278, true, (32149/125000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (32149/125000)⟩, ⟨157, true, (151013/1000000)⟩, ⟨57, true, (88359/500000)⟩, ⟨247, true, (83173/500000)⟩, ⟨346, true, (130911/500000)⟩, ⟨678, true, (10531/62500)⟩, ⟨167, true, (13277/125000)⟩, ⟨367, true, (41111/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 83, [66, 45, 58, 43, 35, 91, 83], ⟨479, true, (13021/100000)⟩⟩, ⟨.polynomial 35, [18, 44, 33, 92, 23, 46, 84], ⟨789, true, (110287/1000000)⟩⟩, ⟨.polynomial 95, [112, 110, 6], ⟨34, true, (223911/500000)⟩⟩, ⟨.polynomial 37, [113, 107, 10], ⟨37, true, (87611/250000)⟩⟩, ⟨.polynomial 39, [111, 14, 92], ⟨14, true, (164681/500000)⟩⟩, ⟨.polynomial 41, [7, 68, 58], ⟨58, true, (34909/50000)⟩⟩, ⟨.polynomial 42, [110, 109, 11], ⟨78, true, (5539/15625)⟩⟩, ⟨.polynomial 44, [56, 19, 98], ⟨239, true, (487753/1000000)⟩⟩]
def state78 : List Endpoint := [⟨239, true, (487753/1000000)⟩, ⟨78, true, (5539/15625)⟩, ⟨58, true, (34909/50000)⟩, ⟨14, true, (164681/500000)⟩, ⟨37, true, (87611/250000)⟩, ⟨34, true, (223911/500000)⟩, ⟨789, true, (110287/1000000)⟩, ⟨479, true, (13021/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨239, true, (487753/1000000)⟩, ⟨78, true, (5539/15625)⟩, ⟨58, true, (34909/50000)⟩, ⟨14, true, (164681/500000)⟩, ⟨37, true, (87611/250000)⟩, ⟨34, true, (223911/500000)⟩, ⟨789, true, (110287/1000000)⟩, ⟨479, true, (13021/100000)⟩, ⟨278, true, (32149/125000)⟩, ⟨157, true, (151013/1000000)⟩, ⟨57, true, (88359/500000)⟩, ⟨247, true, (83173/500000)⟩, ⟨678, true, (10531/62500)⟩, ⟨167, true, (13277/125000)⟩, ⟨367, true, (41111/250000)⟩, ⟨145, true, (89217/500000)⟩, ⟨256, true, (107239/1000000)⟩, ⟨357, true, (131681/1000000)⟩, ⟨279, true, (72161/500000)⟩, ⟨259, true, (137427/1000000)⟩, ⟨59, true, (109173/1000000)⟩, ⟨489, true, (25773/200000)⟩, ⟨389, true, (1601/15625)⟩, ⟨358, true, (49141/500000)⟩, ⟨149, true, (150867/1000000)⟩, ⟨589, true, (108709/1000000)⟩, ⟨138, true, (53397/500000)⟩, ⟨38, true, (98359/1000000)⟩, ⟨69, true, (165263/1000000)⟩, ⟨15, true, (113179/1000000)⟩, ⟨456, true, (86719/250000)⟩, ⟨139, true, (11103/31250)⟩, ⟨129, true, (10807/31250)⟩, ⟨48, true, (445297/1000000)⟩, ⟨37, false, (260207/500000)⟩, ⟨357, false, (320113/1000000)⟩, ⟨79, true, (56479/250000)⟩, ⟨579, true, (97651/1000000)⟩, ⟨679, true, (134713/1000000)⟩, ⟨179, true, (10581/62500)⟩, ⟨379, false, (129567/500000)⟩, ⟨356, false, (120423/200000)⟩, ⟨78, false, (517671/1000000)⟩, ⟨27, false, (457147/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 42, 44, 48, 51, 53, 54, 55, 56, 60, 63, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 45, [11, 18, 7], ⟨249, true, (220439/500000)⟩⟩, ⟨.polynomial 84, [74, 73, 14], ⟨127, true, (36527/125000)⟩⟩, ⟨.polynomial 49, [10, 20, 8], ⟨289, true, (511801/1000000)⟩⟩, ⟨.polynomial 51, [17, 69, 41], ⟨369, true, (392157/1000000)⟩⟩, ⟨.polynomial 52, [16, 42, 10], ⟨689, true, (51687/125000)⟩⟩, ⟨.polynomial 54, [93, 47], ⟨28, true, (137817/1000000)⟩⟩, ⟨.polynomial 87, [36, 47], ⟨345, true, (17839/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [50, 79, 86, 96, 27, 26, 44], ⟨569, true, (54043/500000)⟩⟩]
def state79 : List Endpoint := [⟨569, true, (54043/500000)⟩, ⟨345, true, (17839/125000)⟩, ⟨28, true, (137817/1000000)⟩, ⟨689, true, (51687/125000)⟩, ⟨369, true, (392157/1000000)⟩, ⟨289, true, (511801/1000000)⟩, ⟨127, true, (36527/125000)⟩, ⟨249, true, (220439/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [51, 80, 87, 97, 88, 40, 47], ⟨169, true, (79977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 80, 37, 98, 19, 83, 46], ⟨567, true, (13477/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [44, 24, 89, 95, 39, 78, 19], ⟨156, true, (88941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 7, 39, 96, 44, 81, 32], ⟨468, true, (32697/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [69, 78, 48, 16, 72, 71], ⟨27, false, (457053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [70, 79, 49, 17, 40, 66], ⟨78, false, (516983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [71, 80, 50, 18, 16, 37, 39], ⟨578, true, (33821/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [69, 0, 16, 25, 69], ⟨578, false, (345281/1000000)⟩⟩]
def state80 : List Endpoint := [⟨578, false, (345281/1000000)⟩, ⟨578, true, (33821/200000)⟩, ⟨78, false, (516983/1000000)⟩, ⟨27, false, (457053/1000000)⟩, ⟨468, true, (32697/125000)⟩, ⟨156, true, (88941/500000)⟩, ⟨567, true, (13477/125000)⟩, ⟨169, true, (79977/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [2, 28, 94, 95, 26, 18], ⟨56, true, (31477/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [3, 29, 95, 96, 53, 94], ⟨69, true, (165483/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [4, 30, 96, 97, 76, 53, 41], ⟨356, false, (120211/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [5, 31, 97, 98, 76, 59, 41], ⟨369, false, (28277/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [6, 32, 98, 99, 74, 4], ⟨568, false, (311631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 16, 3, 99, 112, 97, 21], ⟨236, true, (26977/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [75, 28, 58, 23, 113, 98, 22], ⟨237, true, (15791/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,9, true⟩, [76, 29, 59, 24, 80, 45], ⟨379, false, (128559/500000)⟩⟩]
def state81 : List Endpoint := [⟨379, false, (128559/500000)⟩, ⟨237, true, (15791/62500)⟩, ⟨236, true, (26977/200000)⟩, ⟨568, false, (311631/500000)⟩, ⟨369, false, (28277/50000)⟩, ⟨356, false, (120211/200000)⟩, ⟨69, true, (165483/1000000)⟩, ⟨56, true, (31477/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [76, 41, 98, 1, 56, 55, 85], ⟨179, true, (21201/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [77, 42, 99, 2, 96, 21, 17], ⟨679, true, (13501/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 89, 24, 37, 45, 90, 87], ⟨579, true, (97713/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [73, 18, 98, 100, 102, 26], ⟨246, true, (5789/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 19, 99, 101, 104, 54, 50], ⟨368, true, (24199/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [75, 20, 100, 102, 78, 53], ⟨146, false, (141431/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 20, 44, 47, 114, 50, 12], ⟨79, true, (113207/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 97, 45, 24, 61, 95], ⟨457, true, (18327/125000)⟩⟩]
def state82 : List Endpoint := [⟨457, true, (18327/125000)⟩, ⟨79, true, (113207/500000)⟩, ⟨146, false, (141431/250000)⟩, ⟨368, true, (24199/250000)⟩, ⟨246, true, (5789/31250)⟩, ⟨579, true, (97713/1000000)⟩, ⟨679, true, (13501/100000)⟩, ⟨179, true, (21201/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨457, true, (18327/125000)⟩, ⟨79, true, (113207/500000)⟩, ⟨146, false, (141431/250000)⟩, ⟨368, true, (24199/250000)⟩, ⟨246, true, (5789/31250)⟩, ⟨579, true, (97713/1000000)⟩, ⟨679, true, (13501/100000)⟩, ⟨179, true, (21201/125000)⟩, ⟨379, false, (128559/500000)⟩, ⟨237, true, (15791/62500)⟩, ⟨236, true, (26977/200000)⟩, ⟨568, false, (311631/500000)⟩, ⟨369, false, (28277/50000)⟩, ⟨356, false, (120211/200000)⟩, ⟨69, true, (165483/1000000)⟩, ⟨56, true, (31477/200000)⟩, ⟨578, true, (33821/200000)⟩, ⟨78, false, (516983/1000000)⟩, ⟨27, false, (457053/1000000)⟩, ⟨468, true, (32697/125000)⟩, ⟨156, true, (88941/500000)⟩, ⟨567, true, (13477/125000)⟩, ⟨169, true, (79977/500000)⟩, ⟨345, true, (17839/125000)⟩, ⟨28, true, (137817/1000000)⟩, ⟨289, true, (511801/1000000)⟩, ⟨249, true, (220439/500000)⟩, ⟨78, true, (5539/15625)⟩, ⟨14, true, (164681/500000)⟩, ⟨37, true, (87611/250000)⟩, ⟨34, true, (223911/500000)⟩, ⟨789, true, (110287/1000000)⟩, ⟨479, true, (13021/100000)⟩, ⟨57, true, (88359/500000)⟩, ⟨678, true, (10531/62500)⟩, ⟨167, true, (13277/125000)⟩, ⟨367, true, (41111/250000)⟩, ⟨145, true, (89217/500000)⟩, ⟨256, true, (107239/1000000)⟩, ⟨279, true, (72161/500000)⟩, ⟨59, true, (109173/1000000)⟩, ⟨489, true, (25773/200000)⟩, ⟨389, true, (1601/15625)⟩, ⟨358, true, (49141/500000)⟩, ⟨138, true, (53397/500000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 33, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 58, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 35, 61, 62, 69, 44, 3], ⟨378, true, (95891/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 35, 17, 22, 14, 44], ⟨357, false, (317587/1000000)⟩⟩, ⟨.polynomial 58, [90, 84, 6], ⟨24, true, (23203/62500)⟩⟩, ⟨.polynomial 59, [91, 18, 41], ⟨25, true, (44703/125000)⟩⟩, ⟨.polynomial 0, [92, 18, 74], ⟨29, true, (351483/1000000)⟩⟩, ⟨.polynomial 61, [62, 6, 70], ⟨37, false, (129979/250000)⟩⟩, ⟨.polynomial 62, [87, 39, 6], ⟨45, true, (208167/500000)⟩⟩, ⟨.polynomial 64, [89, 84, 26], ⟨48, true, (55947/125000)⟩⟩]
def state83 : List Endpoint := [⟨48, true, (55947/125000)⟩, ⟨45, true, (208167/500000)⟩, ⟨37, false, (129979/250000)⟩, ⟨29, true, (351483/1000000)⟩, ⟨25, true, (44703/125000)⟩, ⟨24, true, (23203/62500)⟩, ⟨357, false, (317587/1000000)⟩, ⟨378, true, (95891/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 65, [89, 9, 40], ⟨49, true, (56203/125000)⟩⟩, ⟨.polynomial 100, [42, 36, 25], ⟨58, true, (700319/1000000)⟩⟩, ⟨.polynomial 67, [19, 49, 75], ⟨239, true, (244989/500000)⟩⟩, ⟨.polynomial 68, [49, 83, 31], ⟨125, true, (378121/1000000)⟩⟩, ⟨.polynomial 70, [84, 82, 34], ⟨129, true, (172977/500000)⟩⟩, ⟨.polynomial 89, [49, 78, 19], ⟨369, true, (196227/500000)⟩⟩, ⟨.polynomial 73, [14, 75, 35], ⟨456, true, (43429/125000)⟩⟩, ⟨.polynomial 2, [101, 94, 100, 55, 72], ⟨15, true, (113187/1000000)⟩⟩]
def state84 : List Endpoint := [⟨15, true, (113187/1000000)⟩, ⟨456, true, (43429/125000)⟩, ⟨369, true, (196227/500000)⟩, ⟨129, true, (172977/500000)⟩, ⟨125, true, (378121/1000000)⟩, ⟨239, true, (244989/500000)⟩, ⟨58, true, (700319/1000000)⟩, ⟨49, true, (56203/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 101, [49, 93, 6, 94, 33], ⟨56, true, (15777/100000)⟩⟩, ⟨.polynomial 96, [95, 93, 94, 18, 34], ⟨69, true, (165573/1000000)⟩⟩, ⟨.polynomial 75, [108, 60, 101, 93, 69], ⟨38, true, (98369/1000000)⟩⟩, ⟨.polynomial 8, [105, 82, 59, 42, 75], ⟨359, true, (116119/1000000)⟩⟩, ⟨.polynomial 9, [10, 83, 60, 84, 76], ⟨589, true, (21821/200000)⟩⟩, ⟨.polynomial 10, [95, 81, 8, 58, 68], ⟨149, true, (75749/500000)⟩⟩, ⟨.polynomial 12, [3, 86, 12, 91, 77], ⟨358, true, (24661/250000)⟩⟩, ⟨.polynomial 102, [4, 64, 99, 92, 78], ⟨389, true, (102549/1000000)⟩⟩]
def state85 : List Endpoint := [⟨389, true, (102549/1000000)⟩, ⟨358, true, (24661/250000)⟩, ⟨149, true, (75749/500000)⟩, ⟨589, true, (21821/200000)⟩, ⟨359, true, (116119/1000000)⟩, ⟨38, true, (98369/1000000)⟩, ⟨69, true, (165573/1000000)⟩, ⟨56, true, (15777/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 13, [16, 3, 100, 88, 78], ⟨489, true, (2587/20000)⟩⟩, ⟨.polynomial 14, [108, 85, 104, 5, 71], ⟨59, true, (109189/1000000)⟩⟩, ⟨.polynomial 15, [52, 86, 13, 89, 71], ⟨259, true, (137829/1000000)⟩⟩, ⟨.polynomial 97, [100, 103, 32, 51, 0, 54, 81], ⟨279, true, (28949/200000)⟩⟩, ⟨.polynomial 19, [33, 9, 93, 18, 8, 55, 81], ⟨357, true, (132237/1000000)⟩⟩, ⟨.polynomial 22, [57, 102, 91, 25, 110, 17, 79], ⟨17, true, (143557/1000000)⟩⟩, ⟨.polynomial 23, [116, 100, 10, 118, 4, 40, 87], ⟨256, true, (10731/100000)⟩⟩, ⟨.polynomial 26, [115, 3, 109, 20, 60, 101, 90], ⟨367, true, (20647/125000)⟩⟩]
def state86 : List Endpoint := [⟨367, true, (20647/125000)⟩, ⟨256, true, (10731/100000)⟩, ⟨17, true, (143557/1000000)⟩, ⟨357, true, (132237/1000000)⟩, ⟨279, true, (28949/200000)⟩, ⟨259, true, (137829/1000000)⟩, ⟨59, true, (109189/1000000)⟩, ⟨489, true, (2587/20000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 93, [112, 4, 110, 19, 2, 102, 91], ⟨167, true, (106341/1000000)⟩⟩, ⟨.polynomial 27, [111, 58, 60, 103, 110, 5, 92], ⟨678, true, (84757/500000)⟩⟩, ⟨.polynomial 99, [26, 20, 9, 118, 25, 37, 87], ⟨346, true, (263783/1000000)⟩⟩, ⟨.polynomial 28, [32, 100, 116, 24, 122, 103, 92], ⟨247, true, (166701/1000000)⟩⟩, ⟨.polynomial 98, [19, 101, 57, 119, 114, 16, 48], ⟨57, true, (35469/200000)⟩⟩, ⟨.polynomial 32, [111, 42, 15, 110, 24, 37, 85], ⟨157, true, (9457/62500)⟩⟩, ⟨.polynomial 82, [128, 69, 27, 65, 33, 37, 95], ⟨278, true, (259321/1000000)⟩⟩, ⟨.polynomial 83, [69, 44, 62, 40, 32, 104, 97], ⟨479, true, (130963/1000000)⟩⟩]
def state87 : List Endpoint := [⟨479, true, (130963/1000000)⟩, ⟨278, true, (259321/1000000)⟩, ⟨157, true, (9457/62500)⟩, ⟨57, true, (35469/200000)⟩, ⟨247, true, (166701/1000000)⟩, ⟨346, true, (263783/1000000)⟩, ⟨678, true, (84757/500000)⟩, ⟨167, true, (106341/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨479, true, (130963/1000000)⟩, ⟨278, true, (259321/1000000)⟩, ⟨157, true, (9457/62500)⟩, ⟨57, true, (35469/200000)⟩, ⟨247, true, (166701/1000000)⟩, ⟨346, true, (263783/1000000)⟩, ⟨678, true, (84757/500000)⟩, ⟨167, true, (106341/1000000)⟩, ⟨367, true, (20647/125000)⟩, ⟨256, true, (10731/100000)⟩, ⟨17, true, (143557/1000000)⟩, ⟨357, true, (132237/1000000)⟩, ⟨279, true, (28949/200000)⟩, ⟨259, true, (137829/1000000)⟩, ⟨59, true, (109189/1000000)⟩, ⟨489, true, (2587/20000)⟩, ⟨389, true, (102549/1000000)⟩, ⟨358, true, (24661/250000)⟩, ⟨589, true, (21821/200000)⟩, ⟨38, true, (98369/1000000)⟩, ⟨69, true, (165573/1000000)⟩, ⟨15, true, (113187/1000000)⟩, ⟨456, true, (43429/125000)⟩, ⟨129, true, (172977/500000)⟩, ⟨58, true, (700319/1000000)⟩, ⟨48, true, (55947/125000)⟩, ⟨37, false, (129979/250000)⟩, ⟨357, false, (317587/1000000)⟩, ⟨79, true, (113207/500000)⟩, ⟨579, true, (97713/1000000)⟩, ⟨679, true, (13501/100000)⟩, ⟨179, true, (21201/125000)⟩, ⟨379, false, (128559/500000)⟩, ⟨237, true, (15791/62500)⟩, ⟨356, false, (120211/200000)⟩, ⟨578, true, (33821/200000)⟩, ⟨78, false, (516983/1000000)⟩, ⟨27, false, (457053/1000000)⟩, ⟨78, true, (5539/15625)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 27, 30, 32, 34, 38, 41, 45, 46, 47, 48, 49, 53, 56, 57, 58, 67, 85, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 35, [17, 28, 24, 56, 19, 29, 49], ⟨789, true, (55377/500000)⟩⟩, ⟨.polynomial 95, [75, 73, 6], ⟨34, true, (449783/1000000)⟩⟩, ⟨.polynomial 37, [76, 70, 10], ⟨37, true, (43897/125000)⟩⟩, ⟨.polynomial 39, [74, 13, 56], ⟨14, true, (329557/1000000)⟩⟩, ⟨.polynomial 41, [7, 42, 39], ⟨58, true, (350473/500000)⟩⟩, ⟨.polynomial 42, [73, 72, 11], ⟨78, true, (177757/500000)⟩⟩, ⟨.polynomial 44, [39, 18, 62], ⟨239, true, (490401/1000000)⟩⟩, ⟨.polynomial 45, [11, 19, 7], ⟨249, true, (442409/1000000)⟩⟩]
def state88 : List Endpoint := [⟨249, true, (442409/1000000)⟩, ⟨239, true, (490401/1000000)⟩, ⟨78, true, (177757/500000)⟩, ⟨58, true, (350473/500000)⟩, ⟨14, true, (329557/1000000)⟩, ⟨37, true, (43897/125000)⟩, ⟨34, true, (449783/1000000)⟩, ⟨789, true, (55377/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 84, [70, 69, 15], ⟨127, true, (292341/1000000)⟩⟩, ⟨.polynomial 49, [10, 21, 8], ⟨289, true, (25741/50000)⟩⟩, ⟨.polynomial 51, [18, 66, 40], ⟨369, true, (196593/500000)⟩⟩, ⟨.polynomial 54, [88, 47], ⟨28, true, (34501/250000)⟩⟩, ⟨.polynomial 87, [34, 46], ⟨345, true, (143301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [50, 74, 81, 91, 27, 26, 42], ⟨569, true, (10821/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [51, 75, 82, 92, 83, 37, 45], ⟨169, true, (80029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 75, 35, 93, 18, 78, 44], ⟨567, true, (107931/1000000)⟩⟩]
def state89 : List Endpoint := [⟨567, true, (107931/1000000)⟩, ⟨169, true, (80029/500000)⟩, ⟨569, true, (10821/100000)⟩, ⟨345, true, (143301/1000000)⟩, ⟨28, true, (34501/250000)⟩, ⟨369, true, (196593/500000)⟩, ⟨289, true, (25741/50000)⟩, ⟨127, true, (292341/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [42, 24, 84, 90, 37, 74, 18], ⟨156, true, (178003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [65, 6, 37, 91, 42, 76, 32], ⟨468, true, (263129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [66, 74, 46, 15, 37, 62], ⟨78, false, (258201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [67, 75, 47, 16, 14, 36, 37], ⟨578, true, (169757/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [1, 26, 87, 88, 23, 15], ⟨56, true, (158173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [2, 27, 88, 89, 49, 87], ⟨69, true, (165759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [3, 28, 89, 90, 71, 49, 39], ⟨356, false, (24009/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [4, 29, 90, 91, 71, 55, 39], ⟨369, false, (564853/1000000)⟩⟩]
def state90 : List Endpoint := [⟨369, false, (564853/1000000)⟩, ⟨356, false, (24009/40000)⟩, ⟨69, true, (165759/1000000)⟩, ⟨56, true, (158173/1000000)⟩, ⟨578, true, (169757/1000000)⟩, ⟨78, false, (258201/500000)⟩, ⟨468, true, (263129/1000000)⟩, ⟨156, true, (178003/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨369, false, (564853/1000000)⟩, ⟨356, false, (24009/40000)⟩, ⟨69, true, (165759/1000000)⟩, ⟨56, true, (158173/1000000)⟩, ⟨578, true, (169757/1000000)⟩, ⟨78, false, (258201/500000)⟩, ⟨468, true, (263129/1000000)⟩, ⟨156, true, (178003/1000000)⟩, ⟨567, true, (107931/1000000)⟩, ⟨169, true, (80029/500000)⟩, ⟨569, true, (10821/100000)⟩, ⟨345, true, (143301/1000000)⟩, ⟨28, true, (34501/250000)⟩, ⟨369, true, (196593/500000)⟩, ⟨289, true, (25741/50000)⟩, ⟨127, true, (292341/1000000)⟩, ⟨249, true, (442409/1000000)⟩, ⟨239, true, (490401/1000000)⟩, ⟨78, true, (177757/500000)⟩, ⟨14, true, (329557/1000000)⟩, ⟨37, true, (43897/125000)⟩, ⟨34, true, (449783/1000000)⟩, ⟨789, true, (55377/500000)⟩, ⟨57, true, (35469/200000)⟩, ⟨247, true, (166701/1000000)⟩, ⟨367, true, (20647/125000)⟩, ⟨256, true, (10731/100000)⟩, ⟨357, true, (132237/1000000)⟩, ⟨279, true, (28949/200000)⟩, ⟨259, true, (137829/1000000)⟩, ⟨59, true, (109189/1000000)⟩, ⟨389, true, (102549/1000000)⟩, ⟨456, true, (43429/125000)⟩, ⟨79, true, (113207/500000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 32, 33, 35, 36, 37, 38, 40, 46, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [39, 22, 33, 18, 72, 59, 17], ⟨237, true, (254189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [39, 28, 58, 0, 55, 14, 11], ⟨679, true, (135209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 50, 17, 26, 31, 51, 48], ⟨579, true, (24439/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [4, 11, 28, 30, 69, 33, 5], ⟨79, true, (226811/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [4, 2, 55, 29, 15, 36, 53], ⟨457, true, (146931/1000000)⟩⟩, ⟨.polynomial 59, [75, 8, 31], ⟨25, true, (358483/1000000)⟩⟩, ⟨.polynomial 62, [70, 29, 1], ⟨45, true, (104319/250000)⟩⟩, ⟨.polynomial 64, [72, 68, 13], ⟨48, true, (449129/1000000)⟩⟩]
def state91 : List Endpoint := [⟨48, true, (449129/1000000)⟩, ⟨45, true, (104319/250000)⟩, ⟨25, true, (358483/1000000)⟩, ⟨457, true, (146931/1000000)⟩, ⟨79, true, (226811/1000000)⟩, ⟨579, true, (24439/250000)⟩, ⟨679, true, (135209/1000000)⟩, ⟨237, true, (254189/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 100, [31, 26, 12], ⟨58, true, (87827/125000)⟩⟩, ⟨.polynomial 67, [8, 37, 60], ⟨239, true, (245967/500000)⟩⟩, ⟨.polynomial 68, [36, 66, 17], ⟨125, true, (378313/1000000)⟩⟩, ⟨.polynomial 70, [67, 65, 20], ⟨129, true, (173029/500000)⟩⟩, ⟨.polynomial 101, [35, 73, 3, 74, 17], ⟨56, true, (79237/500000)⟩⟩, ⟨.polynomial 75, [85, 44, 79, 72, 50], ⟨38, true, (4919/50000)⟩⟩, ⟨.polynomial 8, [83, 63, 44, 25, 56], ⟨359, true, (23243/200000)⟩⟩, ⟨.polynomial 9, [6, 64, 45, 65, 57], ⟨589, true, (109417/1000000)⟩⟩]
def state92 : List Endpoint := [⟨589, true, (109417/1000000)⟩, ⟨359, true, (23243/200000)⟩, ⟨38, true, (4919/50000)⟩, ⟨56, true, (79237/500000)⟩, ⟨129, true, (173029/500000)⟩, ⟨125, true, (378313/1000000)⟩, ⟨239, true, (245967/500000)⟩, ⟨58, true, (87827/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 12, [2, 66, 7, 69, 57], ⟨358, true, (98929/1000000)⟩⟩, ⟨.polynomial 13, [9, 1, 77, 67, 57], ⟨489, true, (129703/1000000)⟩⟩, ⟨.polynomial 15, [34, 64, 6, 67, 52], ⟨259, true, (34529/250000)⟩⟩, ⟨.polynomial 97, [76, 79, 16, 31, 0, 37, 59], ⟨279, true, (145049/1000000)⟩⟩, ⟨.polynomial 19, [17, 6, 71, 11, 5, 38, 59], ⟨357, true, (132661/1000000)⟩⟩, ⟨.polynomial 22, [40, 78, 69, 15, 85, 10, 57], ⟨17, true, (5749/40000)⟩⟩, ⟨.polynomial 26, [89, 2, 84, 12, 42, 76, 67], ⟨367, true, (82839/500000)⟩⟩, ⟨.polynomial 93, [86, 3, 85, 11, 1, 77, 68], ⟨167, true, (53219/500000)⟩⟩]
def state93 : List Endpoint := [⟨167, true, (53219/500000)⟩, ⟨367, true, (82839/500000)⟩, ⟨17, true, (5749/40000)⟩, ⟨357, true, (132661/1000000)⟩, ⟨279, true, (145049/1000000)⟩, ⟨259, true, (34529/250000)⟩, ⟨489, true, (129703/1000000)⟩, ⟨358, true, (98929/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨167, true, (53219/500000)⟩, ⟨367, true, (82839/500000)⟩, ⟨17, true, (5749/40000)⟩, ⟨357, true, (132661/1000000)⟩, ⟨279, true, (145049/1000000)⟩, ⟨489, true, (129703/1000000)⟩, ⟨358, true, (98929/1000000)⟩, ⟨359, true, (23243/200000)⟩, ⟨38, true, (4919/50000)⟩, ⟨56, true, (79237/500000)⟩, ⟨129, true, (173029/500000)⟩, ⟨58, true, (87827/125000)⟩, ⟨48, true, (449129/1000000)⟩, ⟨45, true, (104319/250000)⟩, ⟨79, true, (226811/1000000)⟩, ⟨579, true, (24439/250000)⟩, ⟨237, true, (254189/1000000)⟩, ⟨369, false, (564853/1000000)⟩, ⟨578, true, (169757/1000000)⟩, ⟨567, true, (107931/1000000)⟩, ⟨345, true, (143301/1000000)⟩, ⟨289, true, (25741/50000)⟩, ⟨78, true, (177757/500000)⟩, ⟨34, true, (449783/1000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 15, 16, 17, 20, 21, 23, 24, 28, 32, 35, 38, 42, 45, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 27, [40, 21, 22, 33, 39, 4, 26], ⟨678, true, (85121/500000)⟩⟩, ⟨.polynomial 98, [10, 31, 20, 45, 41, 8, 18], ⟨57, true, (88917/500000)⟩⟩, ⟨.polynomial 83, [25, 17, 22, 16, 15, 32, 27], ⟨479, true, (131521/1000000)⟩⟩, ⟨.polynomial 35, [9, 17, 14, 33, 11, 18, 28], ⟨789, true, (111123/1000000)⟩⟩, ⟨.polynomial 37, [49, 44, 5], ⟨37, true, (175839/500000)⟩⟩, ⟨.polynomial 39, [47, 7, 34], ⟨14, true, (13189/40000)⟩⟩, ⟨.polynomial 103, [48, 20, 3], ⟨49, true, (112833/250000)⟩⟩, ⟨.polynomial 41, [5, 29, 25], ⟨58, true, (140621/200000)⟩⟩]
def state94 : List Endpoint := [⟨58, true, (140621/200000)⟩, ⟨49, true, (112833/250000)⟩, ⟨14, true, (13189/40000)⟩, ⟨37, true, (175839/500000)⟩, ⟨789, true, (111123/1000000)⟩, ⟨479, true, (131521/1000000)⟩, ⟨57, true, (88917/500000)⟩, ⟨678, true, (85121/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 42, [48, 47, 7], ⟨78, true, (178121/500000)⟩⟩, ⟨.polynomial 104, [0, 23, 5], ⟨89, true, (21693/31250)⟩⟩, ⟨.polynomial 43, [26, 46, 13], ⟨235, true, (9597/20000)⟩⟩, ⟨.polynomial 44, [27, 15, 41], ⟨239, true, (246119/500000)⟩⟩, ⟨.polynomial 84, [47, 46, 12], ⟨127, true, (146219/500000)⟩⟩, ⟨.polynomial 105, [42, 41, 13], ⟨146, true, (146219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [38, 44, 28, 9, 26, 46, 19], ⟨478, true, (73919/500000)⟩⟩]
def state95 : List Endpoint := [⟨478, true, (73919/500000)⟩, ⟨146, true, (146219/500000)⟩, ⟨127, true, (146219/500000)⟩, ⟨239, true, (246119/500000)⟩, ⟨235, true, (9597/20000)⟩, ⟨89, true, (21693/31250)⟩, ⟨78, true, (178121/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-449129/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-140621/200000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-21693/31250),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-112833/250000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-9597/20000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-246119/500000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-173029/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-73919/500000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-132661/1000000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-175839/500000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-146219/500000),[])]
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-146219/500000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-178121/500000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,2,7,9) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[8, 13]), (-1,[9, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor37 : Polynomial := [(1,[5]), (-1,[0]), ((-13189/40000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[2]),(-1,[4])]
def factor43 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (449129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((449129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (140621/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((140621/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (21693/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((21693/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (112833/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((112833/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (9597/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((9597/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (246119/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((246119/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (173029/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((173029/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (73919/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((73919/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (132661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((132661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (175839/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((175839/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (146219/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((146219/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (146219/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((146219/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (178121/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((178121/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,9) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (13189/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((13189/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((2531/20000),(498383/1000000)), ((66319/500000),(375327/1000000)), ((44447/62500),(867373/1000000)), ((575461/1000000),(413851/500000)), ((575461/1000000),(867373/1000000)), ((306711/500000),(413851/500000)), ((164703/1000000),(191873/500000)), ((219523/1000000),(500839/1000000)), ((87567/200000),(316829/500000)), ((482767/1000000),(367491/500000)), ((86759/100000),1), ((2531/20000),(378979/1000000)), ((81903/250000),(31657/55000)), ((866599/1000000),1)]

def box0 : Box := [((31/251),(545291/1000000)), ((31/251),(528279/1000000)), ((355343/500000),(220/251)), ((286317/500000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((791991/1000000),1), ((31/251),(213683/500000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(355343/500000)⟩, ⟨0,13,true,(52137/62500)⟩, ⟨1,3,true,(286317/500000)⟩, ⟨1,11,false,(213683/500000)⟩, ⟨2,10,true,(145813/200000)⟩, ⟨3,0,false,(276539/500000)⟩, ⟨3,10,true,(791991/1000000)⟩, ⟨4,0,false,(545291/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(545291/1000000)), ((31/251),(384257/1000000)), ((355343/500000),(220/251)), ((286317/500000),(220/251)), ((539897/1000000),(220/251)), ((580113/1000000),(833359/1000000)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((857557/1000000),1), ((31/251),(213683/500000)), ((318409/1000000),(31657/55000)), ((26211/31250),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(79329/200000)⟩, ⟨6,1,false,(384257/1000000)⟩, ⟨7,5,true,(580113/1000000)⟩, ⟨8,12,true,(318409/1000000)⟩, ⟨9,10,true,(857557/1000000)⟩, ⟨10,4,true,(539897/1000000)⟩, ⟨10,5,false,(833359/1000000)⟩, ⟨10,13,true,(26211/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(545291/1000000)), ((31/251),(384257/1000000)), ((355343/500000),(220/251)), ((286317/500000),(220/251)), ((539897/1000000),(220/251)), ((580113/1000000),(833359/1000000)), ((149079/1000000),(20289/50000)), ((43301/200000),(580439/1000000)), ((17231/50000),(657243/1000000)), ((419561/1000000),(387513/500000)), ((857557/1000000),1), ((31/251),(213683/500000)), ((318409/1000000),(31657/55000)), ((26211/31250),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(131013/1000000)⟩, ⟨12,6,false,(537187/1000000)⟩, ⟨13,8,false,(160733/200000)⟩, ⟨14,9,false,(387513/500000)⟩, ⟨15,6,true,(149079/1000000)⟩, ⟨16,6,false,(20289/50000)⟩, ⟨17,8,false,(371917/500000)⟩, ⟨18,8,false,(657243/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(545291/1000000)), ((31/251),(384257/1000000)), ((355343/500000),(868987/1000000)), ((286317/500000),(833359/1000000)), ((539897/1000000),(868987/1000000)), ((580113/1000000),(833359/1000000)), ((149079/1000000),(20289/50000)), ((43301/200000),(22337/40000)), ((396439/1000000),(657243/1000000)), ((479747/1000000),(387513/500000)), ((857557/1000000),1), ((31/251),(213683/500000)), ((318409/1000000),(31657/55000)), ((26211/31250),1)]
def cutGroup3 : List Cut := [⟨19,9,true,(432127/1000000)⟩, ⟨20,8,true,(359559/1000000)⟩, ⟨21,7,false,(22337/40000)⟩, ⟨22,8,true,(396439/1000000)⟩, ⟨23,9,true,(479747/1000000)⟩, ⟨24,3,false,(833359/1000000)⟩, ⟨25,2,false,(868987/1000000)⟩, ⟨26,4,false,(868987/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31523/250000),(545291/1000000)), ((131433/1000000),(384257/1000000)), ((355343/500000),(868987/1000000)), ((286317/500000),(831087/1000000)), ((286317/500000),(868987/1000000)), ((580113/1000000),(831087/1000000)), ((149079/1000000),(20289/50000)), ((43301/200000),(273219/500000)), ((203049/500000),(657243/1000000)), ((479747/1000000),(387513/500000)), ((857557/1000000),1), ((31/251),(213683/500000)), ((318409/1000000),(31657/55000)), ((26211/31250),1)]
def cutGroup4 : List Cut := [⟨27,3,false,(831087/1000000)⟩, ⟨28,5,false,(831087/1000000)⟩, ⟨29,1,true,(131433/1000000)⟩, ⟨30,4,true,(286317/500000)⟩, ⟨31,8,true,(400657/1000000)⟩, ⟨32,8,true,(203049/500000)⟩, ⟨33,7,false,(273219/500000)⟩, ⟨34,0,true,(31523/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31523/250000),(250681/500000)), ((26383/200000),(376749/1000000)), ((142217/200000),(868987/1000000)), ((286317/500000),(831087/1000000)), ((286317/500000),(868987/1000000)), ((580113/1000000),(831087/1000000)), ((149079/1000000),(20289/50000)), ((43301/200000),(273219/500000)), ((203049/500000),(657243/1000000)), ((479747/1000000),(387513/500000)), ((857557/1000000),1), ((63087/500000),(190979/500000)), ((318409/1000000),(31657/55000)), ((210301/250000),1)]
def cutGroup5 : List Cut := [⟨35,1,true,(26383/200000)⟩, ⟨0,2,true,(142217/200000)⟩, ⟨0,13,true,(210301/250000)⟩, ⟨36,0,false,(63753/125000)⟩, ⟨1,11,false,(190979/500000)⟩, ⟨37,0,false,(250681/500000)⟩, ⟨38,11,true,(63087/500000)⟩, ⟨6,1,false,(376749/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31523/250000),(250681/500000)), ((26383/200000),(376749/1000000)), ((142217/200000),(868069/1000000)), ((286317/500000),(831087/1000000)), ((286317/500000),(868987/1000000)), ((152783/250000),(828559/1000000)), ((149079/1000000),(20289/50000)), ((43301/200000),(545803/1000000)), ((203049/500000),(657243/1000000)), ((479747/1000000),(737221/1000000)), ((866849/1000000),1), ((63087/500000),(190979/500000)), ((326529/1000000),(31657/55000)), ((864273/1000000),1)]
def cutGroup6 : List Cut := [⟨7,5,true,(152783/250000)⟩, ⟨8,12,true,(326529/1000000)⟩, ⟨9,2,false,(868069/1000000)⟩, ⟨9,10,true,(866849/1000000)⟩, ⟨10,5,false,(828559/1000000)⟩, ⟨10,13,true,(864273/1000000)⟩, ⟨39,7,false,(545803/1000000)⟩, ⟨14,9,false,(737221/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31523/250000),(250681/500000)), ((26383/200000),(376749/1000000)), ((142217/200000),(868069/1000000)), ((286317/500000),(831087/1000000)), ((286317/500000),(868987/1000000)), ((152783/250000),(828559/1000000)), ((157841/1000000),(24617/62500)), ((6847/31250),(537117/1000000)), ((109087/250000),(2539/4000)), ((482369/1000000),(737221/1000000)), ((866849/1000000),1), ((63087/500000),(190979/500000)), ((326529/1000000),(31657/55000)), ((864273/1000000),1)]
def cutGroup7 : List Cut := [⟨40,7,false,(271079/500000)⟩, ⟨41,7,true,(6847/31250)⟩, ⟨15,6,true,(157841/1000000)⟩, ⟨16,6,false,(24617/62500)⟩, ⟨18,8,false,(2539/4000)⟩, ⟨21,7,false,(537117/1000000)⟩, ⟨22,8,true,(109087/250000)⟩, ⟨23,9,true,(482369/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31583/250000),(250681/500000)), ((26383/200000),(376749/1000000)), ((142217/200000),(173513/200000)), ((286317/500000),(207027/250000)), ((286317/500000),(173513/200000)), ((152783/250000),(207027/250000)), ((157841/1000000),(24617/62500)), ((6847/31250),(537117/1000000)), ((109087/250000),(2539/4000)), ((482369/1000000),(737221/1000000)), ((866849/1000000),1), ((31583/250000),(190979/500000)), ((326529/1000000),(31657/55000)), ((864273/1000000),1)]
def cutGroup8 : List Cut := [⟨24,3,false,(828559/1000000)⟩, ⟨42,4,false,(868069/1000000)⟩, ⟨43,0,true,(31583/250000)⟩, ⟨44,11,true,(31583/250000)⟩, ⟨25,2,false,(173513/200000)⟩, ⟨26,4,false,(173513/200000)⟩, ⟨27,3,false,(207027/250000)⟩, ⟨28,5,false,(207027/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63261/500000),(498383/1000000)), ((33139/250000),(376749/1000000)), ((44447/62500),(173513/200000)), ((575461/1000000),(207027/250000)), ((286317/500000),(173513/200000)), ((152783/250000),(207027/250000)), ((157841/1000000),(24617/62500)), ((6847/31250),(106833/200000)), ((109087/250000),(2539/4000)), ((482369/1000000),(737221/1000000)), ((866849/1000000),1), ((31583/250000),(378979/1000000)), ((326529/1000000),(31657/55000)), ((864273/1000000),1)]
def cutGroup9 : List Cut := [⟨29,1,true,(3313/25000)⟩, ⟨45,7,false,(106833/200000)⟩, ⟨34,0,true,(63261/500000)⟩, ⟨35,1,true,(33139/250000)⟩, ⟨0,2,true,(44447/62500)⟩, ⟨1,3,true,(575461/1000000)⟩, ⟨1,11,false,(378979/1000000)⟩, ⟨37,0,false,(498383/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63261/500000),(498383/1000000)), ((33139/250000),(375327/1000000)), ((44447/62500),(433721/500000)), ((575461/1000000),(207027/250000)), ((286317/500000),(173513/200000)), ((306711/500000),(827763/1000000)), ((157841/1000000),(24617/62500)), ((6847/31250),(106833/200000)), ((109087/250000),(2539/4000)), ((482369/1000000),(737221/1000000)), ((86759/100000),1), ((126529/1000000),(378979/1000000)), ((81903/250000),(31657/55000)), ((866599/1000000),1)]
def cutGroup10 : List Cut := [⟨38,11,true,(126529/1000000)⟩, ⟨6,1,false,(375327/1000000)⟩, ⟨7,5,true,(306711/500000)⟩, ⟨8,12,true,(81903/250000)⟩, ⟨9,2,false,(433721/500000)⟩, ⟨9,10,true,(86759/100000)⟩, ⟨10,5,false,(827763/1000000)⟩, ⟨10,13,true,(866599/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((63261/500000),(498383/1000000)), ((33139/250000),(375327/1000000)), ((44447/62500),(433721/500000)), ((575461/1000000),(207027/250000)), ((286317/500000),(173513/200000)), ((306711/500000),(827763/1000000)), ((164703/1000000),(191873/500000)), ((219523/1000000),(500839/1000000)), ((87567/200000),(316829/500000)), ((482767/1000000),(367491/500000)), ((86759/100000),1), ((126529/1000000),(378979/1000000)), ((81903/250000),(31657/55000)), ((866599/1000000),1)]
def cutGroup11 : List Cut := [⟨39,7,false,(500839/1000000)⟩, ⟨14,9,false,(367491/500000)⟩, ⟨41,7,true,(219523/1000000)⟩, ⟨15,6,true,(164703/1000000)⟩, ⟨16,6,false,(191873/500000)⟩, ⟨18,8,false,(316829/500000)⟩, ⟨22,8,true,(87567/200000)⟩, ⟨23,9,true,(482767/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((2531/20000),(498383/1000000)), ((33139/250000),(375327/1000000)), ((44447/62500),(867373/1000000)), ((575461/1000000),(413851/500000)), ((286317/500000),(867373/1000000)), ((306711/500000),(413851/500000)), ((164703/1000000),(191873/500000)), ((219523/1000000),(500839/1000000)), ((87567/200000),(316829/500000)), ((482767/1000000),(367491/500000)), ((86759/100000),1), ((2531/20000),(378979/1000000)), ((81903/250000),(31657/55000)), ((866599/1000000),1)]
def cutGroup12 : List Cut := [⟨24,3,false,(827763/1000000)⟩, ⟨42,4,false,(433721/500000)⟩, ⟨43,0,true,(2531/20000)⟩, ⟨44,11,true,(2531/20000)⟩, ⟨25,2,false,(867373/1000000)⟩, ⟨26,4,false,(867373/1000000)⟩, ⟨27,3,false,(413851/500000)⟩, ⟨28,5,false,(413851/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨29,1,true,(66319/500000)⟩, ⟨30,4,true,(575461/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  exact coordinate_bounds p hbox hs hstate95


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-204664624037/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1833162517/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((5236608577/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-43907854437/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-16543552291/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17468288459/125000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-259446655251/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-45818961067/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-49007809047/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-894833676009/5500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((75491119/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-16554902799/62500000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3323409209/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((44579648771/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-77980221357/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (2042138307/5000000000)⟩, ⟨458, false, (80120086777/250000000000)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨139, false, (3786100283167/5500000000000)⟩, ⟨134, false, (413851/500000)⟩, ⟨345, false, (200579856041/500000000000)⟩, ⟨129, false, (2975930724353/5500000000000)⟩, ⟨127, false, (128045449639/250000000000)⟩, ⟨125, false, (195648614573/250000000000)⟩, ⟨249, false, (377581033493/500000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨239, false, (146947/200000)⟩, ⟨123, false, (60814162897/100000000000)⟩, ⟨235, false, (146947/200000)⟩, ⟨234, false, (60814162897/100000000000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨45, false, (615119227029/1000000000000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨34, false, (784025408987/1000000000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨27, false, (404606367887/1000000000000)⟩, ⟨24, false, (621985312313/1000000000000)⟩, ⟨23, false, (73235886701/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (86149/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (37353348371/125000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3680821143/20000000000)⟩, ⟨134, true, (580495653547/1000000000000)⟩, ⟨345, true, (132627/1000000)⟩, ⟨289, true, (385772478077/1100000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (202137685153/500000000000)⟩, ⟨249, true, (4131486519691/11000000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (6485009111/40000000000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (2042138307/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((2042138307/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (80120086777/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((80120086777/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (419504346453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((419504346453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (3786100283167/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((3786100283167/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (413851/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((413851/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (200579856041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((200579856041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (2975930724353/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((2975930724353/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (128045449639/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((128045449639/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (195648614573/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((195648614573/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (377581033493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((377581033493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (413851/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((413851/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (612534633597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((612534633597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (146947/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((146947/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (60814162897/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((60814162897/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (146947/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((146947/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (60814162897/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((60814162897/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (17469/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((17469/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (17469/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((17469/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (21911/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((21911/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (615119227029/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((615119227029/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (182698301707/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((182698301707/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (784025408987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((784025408987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5226436567549/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5226436567549/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (404606367887/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((404606367887/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (621985312313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((621985312313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (73235886701/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((73235886701/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (86149/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-86149/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (37353348371/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-37353348371/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (299420143959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-299420143959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (1555668789693/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-1555668789693/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (3680821143/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-3680821143/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (580495653547/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-580495653547/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132627/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132627/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (385772478077/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-385772478077/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (202137685153/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-202137685153/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (4131486519691/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-4131486519691/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (6485009111/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-6485009111/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (219587029/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-219587029/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(1,[237, 69]), (-1,[379, 26]), (-1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (1,[457, 39]), (-1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 5 1 7
def clause : Clause := [[(-1,[125, 379]), (1,[157, 239]), (-1,[127, 359]), (-1,[257, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,0,4,5,1⟩
def clause : Clause := [[(-1,[49, 159]), (1,[59, 149]), (-1,[19, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (-1,[579, 24]), (1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [[(-1,[126, 79]), (1,[169, 27]), (-1,[269, 17]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (-1,[579, 28]), (1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [[(-1,[27, 389]), (1,[278, 39]), (-1,[78, 239]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 9 4 5 6 7
def clause : Clause := [[(-1,[456, 379]), (-1,[567, 349]), (-1,[467, 359]), (1,[457, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(-1,[347, 569]), (1,[479, 356]), (-1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 6 0 3 7 9
def clause : Clause := [[(-1,[37, 569]), (-1,[379, 56]), (1,[79, 356]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 79, 47], ⟨69, false, (289131/1000000)⟩⟩, ⟨.polynomial 1, [59, 47, 36], ⟨239, true, (557/1600)⟩⟩, ⟨.polynomial 2, [74, 64, 72, 69, 20], ⟨56, true, (129057/1000000)⟩⟩, ⟨.polynomial 3, [73, 63, 71, 65, 2], ⟨48, true, (39121/125000)⟩⟩, ⟨.polynomial 3, [74, 64, 72, 66, 22], ⟨69, true, (129057/1000000)⟩⟩, ⟨.polynomial 4, [64, 52, 3, 56, 11], ⟨236, true, (107789/1000000)⟩⟩, ⟨.polynomial 5, [80, 46, 79, 47, 28], ⟨389, true, (12193/100000)⟩⟩, ⟨.polynomial 6, [74, 39, 73, 40, 26], ⟨589, true, (59493/500000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (59493/500000)⟩, ⟨389, true, (12193/100000)⟩, ⟨236, true, (107789/1000000)⟩, ⟨69, true, (129057/1000000)⟩, ⟨48, true, (39121/125000)⟩, ⟨56, true, (129057/1000000)⟩, ⟨239, true, (557/1600)⟩, ⟨69, false, (289131/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [64, 37, 61, 40, 10], ⟨259, true, (6059/40000)⟩⟩, ⟨.polynomial 8, [53, 38, 48, 41, 11], ⟨359, true, (162159/1000000)⟩⟩, ⟨.polynomial 9, [84, 43, 77, 51, 28], ⟨358, true, (53307/500000)⟩⟩, ⟨.polynomial 10, [84, 40, 75, 1, 14], ⟨59, true, (57833/500000)⟩⟩, ⟨.polynomial 11, [64, 85, 39, 95, 3, 87, 33], ⟨279, true, (26621/200000)⟩⟩, ⟨.polynomial 12, [64, 81, 60, 84, 62, 83, 38], ⟨169, true, (125149/1000000)⟩⟩, ⟨.polynomial 13, [49, 93, 1, 90, 12, 77, 13], ⟨237, true, (184703/1000000)⟩⟩, ⟨.polynomial 14, [42, 89, 50, 82, 5, 76, 31], ⟨357, true, (6869/50000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (6869/50000)⟩, ⟨237, true, (184703/1000000)⟩, ⟨169, true, (125149/1000000)⟩, ⟨279, true, (26621/200000)⟩, ⟨59, true, (57833/500000)⟩, ⟨358, true, (53307/500000)⟩, ⟨359, true, (162159/1000000)⟩, ⟨259, true, (6059/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [91, 7, 51, 97, 89, 68, 30], ⟨79, true, (90339/500000)⟩⟩, ⟨.polynomial 16, [88, 69, 48, 98, 86, 70, 28], ⟨17, true, (1461/10000)⟩⟩, ⟨.polynomial 17, [60, 9, 53, 74, 58, 70, 32], ⟨479, true, (109059/1000000)⟩⟩, ⟨.polynomial 18, [58, 66, 48, 13, 9, 70, 22], ⟨256, true, (29343/250000)⟩⟩, ⟨.polynomial 19, [10, 98, 8, 5, 93, 72, 41], ⟨279, true, (151201/1000000)⟩⟩, ⟨.polynomial 20, [97, 0, 84, 19, 96, 68, 44], ⟨367, true, (76173/500000)⟩⟩, ⟨.polynomial 21, [92, 67, 84, 76, 18, 69, 45], ⟨468, true, (10171/50000)⟩⟩, ⟨.polynomial 22, [86, 68, 84, 70, 85, 2, 46], ⟨678, true, (3057/20000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (3057/20000)⟩, ⟨468, true, (10171/50000)⟩, ⟨367, true, (76173/500000)⟩, ⟨279, true, (151201/1000000)⟩, ⟨256, true, (29343/250000)⟩, ⟨479, true, (109059/1000000)⟩, ⟨17, true, (1461/10000)⟩, ⟨79, true, (90339/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [106, 59, 93, 22, 102, 64, 44], ⟨247, true, (165257/1000000)⟩⟩, ⟨.polynomial 24, [106, 60, 77, 98, 103, 15, 37], ⟨57, true, (36947/200000)⟩⟩, ⟨.polynomial 25, [98, 61, 0, 66, 95, 16, 46], ⟨457, true, (28081/250000)⟩⟩, ⟨.polynomial 26, [1, 20, 88, 17, 94, 62, 47], ⟨578, true, (79661/500000)⟩⟩, ⟨.polynomial 27, [81, 63, 78, 18, 80, 64, 40], ⟨157, true, (37643/250000)⟩⟩, ⟨.polynomial 28, [19, 92, 17, 7, 102, 57, 50], ⟨679, true, (112113/1000000)⟩⟩, ⟨.polynomial 29, [19, 13, 97, 65, 104, 57, 51], ⟨789, true, (108391/1000000)⟩⟩, ⟨.polynomial 30, [52, 5, 15], ⟨37, false, (272629/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (272629/500000)⟩, ⟨789, true, (108391/1000000)⟩, ⟨679, true, (112113/1000000)⟩, ⟨157, true, (37643/250000)⟩, ⟨578, true, (79661/500000)⟩, ⟨457, true, (28081/250000)⟩, ⟨57, true, (36947/200000)⟩, ⟨247, true, (165257/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [108, 95, 10], ⟨37, true, (169173/500000)⟩⟩, ⟨.polynomial 32, [102, 15, 64], ⟨14, true, (3321/10000)⟩⟩, ⟨.polynomial 33, [104, 96, 11], ⟨48, true, (19471/50000)⟩⟩, ⟨.polynomial 34, [9, 52, 7], ⟨78, false, (529393/1000000)⟩⟩, ⟨.polynomial 35, [99, 98, 12], ⟨78, true, (6777/20000)⟩⟩, ⟨.polynomial 36, [22, 16, 72], ⟨239, true, (53613/125000)⟩⟩, ⟨.polynomial 37, [13, 17, 19], ⟨249, true, (425517/1000000)⟩⟩, ⟨.polynomial 38, [90, 86, 25], ⟨129, true, (311149/1000000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (311149/1000000)⟩, ⟨249, true, (425517/1000000)⟩, ⟨239, true, (53613/125000)⟩, ⟨78, true, (6777/20000)⟩, ⟨78, false, (529393/1000000)⟩, ⟨48, true, (19471/50000)⟩, ⟨14, true, (3321/10000)⟩, ⟨37, true, (169173/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [24, 18, 68], ⟨356, true, (191363/500000)⟩⟩, ⟨.polynomial 40, [19, 76, 11], ⟨369, true, (357459/1000000)⟩⟩, ⟨.polynomial 41, [15, 72, 70], ⟨456, true, (74581/250000)⟩⟩, ⟨.polynomial 42, [73, 24, 13], ⟨469, true, (78543/250000)⟩⟩, ⟨.polynomial 43, [20, 14, 13], ⟨689, true, (186677/500000)⟩⟩, ⟨.polynomial 44, [123, 9], ⟨28, true, (6731/50000)⟩⟩, ⟨.polynomial 45, [9, 70], ⟨278, true, (204831/1000000)⟩⟩, ⟨.polynomial 46, [13, 66], ⟨15, true, (132411/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (132411/1000000)⟩, ⟨278, true, (204831/1000000)⟩, ⟨28, true, (6731/50000)⟩, ⟨689, true, (186677/500000)⟩, ⟨469, true, (78543/250000)⟩, ⟨456, true, (74581/250000)⟩, ⟨369, true, (357459/1000000)⟩, ⟨356, true, (191363/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨15, true, (132411/1000000)⟩, ⟨278, true, (204831/1000000)⟩, ⟨28, true, (6731/50000)⟩, ⟨689, true, (186677/500000)⟩, ⟨469, true, (78543/250000)⟩, ⟨456, true, (74581/250000)⟩, ⟨369, true, (357459/1000000)⟩, ⟨356, true, (191363/500000)⟩, ⟨129, true, (311149/1000000)⟩, ⟨249, true, (425517/1000000)⟩, ⟨239, true, (53613/125000)⟩, ⟨78, true, (6777/20000)⟩, ⟨48, true, (19471/50000)⟩, ⟨14, true, (3321/10000)⟩, ⟨37, true, (169173/500000)⟩, ⟨37, false, (272629/500000)⟩, ⟨789, true, (108391/1000000)⟩, ⟨157, true, (37643/250000)⟩, ⟨57, true, (36947/200000)⟩, ⟨247, true, (165257/1000000)⟩, ⟨678, true, (3057/20000)⟩, ⟨367, true, (76173/500000)⟩, ⟨279, true, (151201/1000000)⟩, ⟨256, true, (29343/250000)⟩, ⟨357, true, (6869/50000)⟩, ⟨59, true, (57833/500000)⟩, ⟨358, true, (53307/500000)⟩, ⟨359, true, (162159/1000000)⟩, ⟨259, true, (6059/40000)⟩, ⟨589, true, (59493/500000)⟩, ⟨389, true, (12193/100000)⟩, ⟨69, true, (129057/1000000)⟩, ⟨56, true, (129057/1000000)⟩, ⟨69, false, (289131/1000000)⟩, ⟨149, false, (2042138307/5000000000)⟩, ⟨458, false, (80120086777/250000000000)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨139, false, (3786100283167/5500000000000)⟩, ⟨134, false, (413851/500000)⟩, ⟨345, false, (200579856041/500000000000)⟩, ⟨129, false, (2975930724353/5500000000000)⟩, ⟨127, false, (128045449639/250000000000)⟩, ⟨125, false, (195648614573/250000000000)⟩, ⟨249, false, (377581033493/500000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨239, false, (146947/200000)⟩, ⟨123, false, (60814162897/100000000000)⟩, ⟨235, false, (146947/200000)⟩, ⟨234, false, (60814162897/100000000000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨45, false, (615119227029/1000000000000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨34, false, (784025408987/1000000000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨27, false, (404606367887/1000000000000)⟩, ⟨23, false, (73235886701/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (86149/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3680821143/20000000000)⟩, ⟨134, true, (580495653547/1000000000000)⟩, ⟨345, true, (132627/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 22, 23, 24, 26, 27, 28, 32, 36, 37, 38, 39, 40, 41, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 99, 100, 103, 105, 108, 110, 111, 112, 113, 115, 117, 118, 121, 122, 124, 125, 126, 127, 128, 131] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [8, 41], ⟨179, true, (155367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [59, 78, 85, 96, 26, 29, 61], ⟨569, true, (2233/20000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [60, 79, 86, 97, 87, 10, 1], ⟨169, true, (157477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [60, 79, 34, 98, 21, 82, 63], ⟨567, true, (22191/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 11, 36, 96, 16, 76, 69], ⟨468, true, (111897/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [60, 29, 23, 19, 95, 30], ⟨79, true, (6029/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [21, 27, 90, 98, 6, 76, 23], ⟨156, true, (215063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [61, 74, 1, 21, 103, 54, 47], ⟨127, false, (502299/1000000)⟩⟩]
def state6 : List Endpoint := [⟨127, false, (502299/1000000)⟩, ⟨156, true, (215063/1000000)⟩, ⟨79, true, (6029/31250)⟩, ⟨468, true, (111897/500000)⟩, ⟨567, true, (22191/200000)⟩, ⟨169, true, (157477/1000000)⟩, ⟨569, true, (2233/20000)⟩, ⟨179, true, (155367/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [62, 75, 2, 22, 101, 35], ⟨357, true, (143787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [63, 76, 3, 23, 96, 35, 38], ⟨578, true, (88717/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [62, 5, 93, 99, 66, 82], ⟨346, false, (281853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [63, 6, 94, 100, 64, 46], ⟨456, false, (9889/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [63, 2, 23, 30, 63], ⟨78, false, (511281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [64, 3, 24, 31, 68, 39], ⟨357, false, (162441/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,9, true⟩, [65, 4, 25, 32, 68, 41, 44], ⟨379, false, (243943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [66, 5, 26, 33, 66], ⟨578, false, (69973/200000)⟩⟩]
def state7 : List Endpoint := [⟨578, false, (69973/200000)⟩, ⟨379, false, (243943/1000000)⟩, ⟨357, false, (162441/500000)⟩, ⟨78, false, (511281/1000000)⟩, ⟨456, false, (9889/20000)⟩, ⟨346, false, (281853/500000)⟩, ⟨578, true, (88717/500000)⟩, ⟨357, true, (143787/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [3, 36, 99, 100, 34, 103], ⟨56, true, (79919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [4, 37, 100, 101, 11, 99], ⟨69, true, (10083/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 38, 101, 102, 73, 4, 44], ⟨356, false, (147883/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 39, 102, 103, 73, 4, 49], ⟨369, false, (550531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [7, 40, 103, 104, 71, 4], ⟨568, false, (123867/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [71, 24, 3, 104, 112, 111], ⟨36, true, (23543/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 25, 4, 105, 119, 103, 32], ⟨236, true, (25753/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 39, 17, 34, 120, 104, 33], ⟨237, true, (13957/62500)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (13957/62500)⟩, ⟨236, true, (25753/200000)⟩, ⟨36, true, (23543/250000)⟩, ⟨568, false, (123867/200000)⟩, ⟨369, false, (550531/1000000)⟩, ⟨356, false, (147883/250000)⟩, ⟨69, true, (10083/62500)⟩, ⟨56, true, (79919/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [72, 15, 103, 0, 100, 30, 22], ⟨679, true, (66071/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [71, 92, 47, 1, 84, 82], ⟨27, false, (39257/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 23, 102, 104, 106, 35], ⟨246, true, (192421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 90, 95, 100, 54, 91, 88], ⟨579, true, (10077/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [9, 24, 49, 19, 118, 53, 10], ⟨79, true, (58811/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [9, 4, 96, 50, 104, 34, 93], ⟨457, true, (34299/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [10, 5, 97, 51, 101, 34], ⟨479, true, (120963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [19, 27, 93, 1, 44, 31, 117], ⟨17, true, (77033/500000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (77033/500000)⟩, ⟨479, true, (120963/1000000)⟩, ⟨457, true, (34299/250000)⟩, ⟨79, true, (58811/250000)⟩, ⟨579, true, (10077/100000)⟩, ⟨246, true, (192421/1000000)⟩, ⟨27, false, (39257/100000)⟩, ⟨679, true, (66071/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (77033/500000)⟩, ⟨479, true, (120963/1000000)⟩, ⟨457, true, (34299/250000)⟩, ⟨79, true, (58811/250000)⟩, ⟨579, true, (10077/100000)⟩, ⟨246, true, (192421/1000000)⟩, ⟨27, false, (39257/100000)⟩, ⟨237, true, (13957/62500)⟩, ⟨236, true, (25753/200000)⟩, ⟨36, true, (23543/250000)⟩, ⟨568, false, (123867/200000)⟩, ⟨369, false, (550531/1000000)⟩, ⟨356, false, (147883/250000)⟩, ⟨56, true, (79919/500000)⟩, ⟨346, false, (281853/500000)⟩, ⟨578, true, (88717/500000)⟩, ⟨127, false, (502299/1000000)⟩, ⟨156, true, (215063/1000000)⟩, ⟨567, true, (22191/200000)⟩, ⟨169, true, (157477/1000000)⟩, ⟨15, true, (132411/1000000)⟩, ⟨278, true, (204831/1000000)⟩, ⟨28, true, (6731/50000)⟩, ⟨78, true, (6777/20000)⟩, ⟨789, true, (108391/1000000)⟩, ⟨57, true, (36947/200000)⟩, ⟨247, true, (165257/1000000)⟩, ⟨678, true, (3057/20000)⟩, ⟨367, true, (76173/500000)⟩, ⟨279, true, (151201/1000000)⟩, ⟨256, true, (29343/250000)⟩, ⟨359, true, (162159/1000000)⟩, ⟨389, true, (12193/100000)⟩, ⟨69, false, (289131/1000000)⟩, ⟨149, false, (2042138307/5000000000)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨139, false, (3786100283167/5500000000000)⟩, ⟨345, false, (200579856041/500000000000)⟩, ⟨129, false, (2975930724353/5500000000000)⟩, ⟨125, false, (195648614573/250000000000)⟩, ⟨249, false, (377581033493/500000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨239, false, (146947/200000)⟩, ⟨235, false, (146947/200000)⟩, ⟨234, false, (60814162897/100000000000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨45, false, (615119227029/1000000000000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨34, false, (784025408987/1000000000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (86149/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3680821143/20000000000)⟩, ⟨134, true, (580495653547/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 21, 22, 24, 25, 28, 29, 32, 33, 34, 43, 48, 50, 51, 52, 53, 54, 55, 59, 62, 65, 66, 68, 69, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 125, 126, 127, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [10, 27, 15, 18, 37, 14, 64], ⟨347, false, (20297/50000)⟩⟩, ⟨.polynomial 48, [85, 80, 6], ⟨24, true, (378421/1000000)⟩⟩, ⟨.polynomial 49, [86, 15, 32], ⟨25, true, (37021/100000)⟩⟩, ⟨.polynomial 50, [12, 78, 31], ⟨37, true, (169759/500000)⟩⟩, ⟨.polynomial 51, [54, 7, 64], ⟨37, false, (502203/1000000)⟩⟩, ⟨.polynomial 52, [83, 30, 7], ⟨45, true, (414931/1000000)⟩⟩, ⟨.polynomial 53, [84, 6, 62], ⟨14, true, (170033/500000)⟩⟩, ⟨.polynomial 54, [85, 10, 8], ⟨49, true, (449207/1000000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (449207/1000000)⟩, ⟨14, true, (170033/500000)⟩, ⟨45, true, (414931/1000000)⟩, ⟨37, false, (502203/1000000)⟩, ⟨37, true, (169759/500000)⟩, ⟨25, true, (37021/100000)⟩, ⟨24, true, (378421/1000000)⟩, ⟨347, false, (20297/50000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [33, 31, 23], ⟨58, true, (701019/1000000)⟩⟩, ⟨.polynomial 56, [17, 78, 70], ⟨123, true, (62953/200000)⟩⟩, ⟨.polynomial 1, [17, 39, 70], ⟨239, true, (467513/1000000)⟩⟩, ⟨.polynomial 57, [37, 81, 13], ⟨245, true, (395453/1000000)⟩⟩, ⟨.polynomial 58, [42, 81, 29], ⟨125, true, (85087/200000)⟩⟩, ⟨.polynomial 59, [82, 80, 32], ⟨129, true, (343477/1000000)⟩⟩, ⟨.polynomial 60, [35, 43, 38], ⟨289, true, (464423/1000000)⟩⟩, ⟨.polynomial 61, [17, 70, 33], ⟨456, true, (341151/1000000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (341151/1000000)⟩, ⟨289, true, (464423/1000000)⟩, ⟨129, true, (343477/1000000)⟩, ⟨125, true, (85087/200000)⟩, ⟨245, true, (395453/1000000)⟩, ⟨239, true, (467513/1000000)⟩, ⟨123, true, (62953/200000)⟩, ⟨58, true, (701019/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [98, 91, 25, 41, 11], ⟨56, true, (81579/500000)⟩⟩, ⟨.polynomial 63, [99, 91, 98, 0, 64], ⟨36, true, (47201/500000)⟩⟩, ⟨.polynomial 64, [0, 21, 98, 93, 13], ⟨69, true, (172737/1000000)⟩⟩, ⟨.polynomial 65, [100, 0, 99, 93, 65], ⟨36, true, (47803/500000)⟩⟩, ⟨.polynomial 4, [10, 87, 9, 89, 58], ⟨236, true, (134457/1000000)⟩⟩, ⟨.polynomial 66, [11, 85, 93, 87, 66], ⟨138, true, (136907/1000000)⟩⟩, ⟨.polynomial 67, [16, 76, 42, 79, 57], ⟨59, true, (6067/50000)⟩⟩, ⟨.polynomial 6, [14, 80, 0, 81, 72], ⟨589, true, (31083/250000)⟩⟩]
def state12 : List Endpoint := [⟨589, true, (31083/250000)⟩, ⟨59, true, (6067/50000)⟩, ⟨138, true, (136907/1000000)⟩, ⟨236, true, (134457/1000000)⟩, ⟨36, true, (47803/500000)⟩, ⟨69, true, (172737/1000000)⟩, ⟨36, true, (47201/500000)⟩, ⟨56, true, (81579/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [12, 78, 11, 81, 59], ⟨259, true, (90991/500000)⟩⟩, ⟨.polynomial 68, [9, 79, 82, 42, 60], ⟨569, true, (123307/1000000)⟩⟩, ⟨.polynomial 69, [97, 80, 12, 85, 65], ⟨149, true, (39523/250000)⟩⟩, ⟨.polynomial 9, [108, 85, 18, 91, 75], ⟨358, true, (21509/200000)⟩⟩, ⟨.polynomial 70, [20, 82, 104, 85, 62], ⟨59, true, (123461/1000000)⟩⟩, ⟨.polynomial 71, [99, 21, 33, 27, 4, 107, 78], ⟨279, true, (157423/1000000)⟩⟩, ⟨.polynomial 13, [90, 114, 0, 10, 19, 105, 63], ⟨237, true, (46469/200000)⟩⟩, ⟨.polynomial 72, [100, 34, 98, 31, 17, 106, 37], ⟨169, true, (173597/1000000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (173597/1000000)⟩, ⟨237, true, (46469/200000)⟩, ⟨279, true, (157423/1000000)⟩, ⟨59, true, (123461/1000000)⟩, ⟨358, true, (21509/200000)⟩, ⟨149, true, (39523/250000)⟩, ⟨569, true, (123307/1000000)⟩, ⟨259, true, (90991/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨169, true, (173597/1000000)⟩, ⟨237, true, (46469/200000)⟩, ⟨59, true, (123461/1000000)⟩, ⟨358, true, (21509/200000)⟩, ⟨149, true, (39523/250000)⟩, ⟨569, true, (123307/1000000)⟩, ⟨259, true, (90991/500000)⟩, ⟨589, true, (31083/250000)⟩, ⟨138, true, (136907/1000000)⟩, ⟨236, true, (134457/1000000)⟩, ⟨36, true, (47803/500000)⟩, ⟨69, true, (172737/1000000)⟩, ⟨456, true, (341151/1000000)⟩, ⟨289, true, (464423/1000000)⟩, ⟨129, true, (343477/1000000)⟩, ⟨125, true, (85087/200000)⟩, ⟨239, true, (467513/1000000)⟩, ⟨58, true, (701019/1000000)⟩, ⟨14, true, (170033/500000)⟩, ⟨37, false, (502203/1000000)⟩, ⟨37, true, (169759/500000)⟩, ⟨25, true, (37021/100000)⟩, ⟨24, true, (378421/1000000)⟩, ⟨347, false, (20297/50000)⟩, ⟨79, true, (58811/250000)⟩, ⟨579, true, (10077/100000)⟩, ⟨27, false, (39257/100000)⟩, ⟨369, false, (550531/1000000)⟩, ⟨356, false, (147883/250000)⟩, ⟨578, true, (88717/500000)⟩, ⟨127, false, (502299/1000000)⟩, ⟨567, true, (22191/200000)⟩, ⟨28, true, (6731/50000)⟩, ⟨78, true, (6777/20000)⟩, ⟨359, true, (162159/1000000)⟩, ⟨389, true, (12193/100000)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨139, false, (3786100283167/5500000000000)⟩, ⟨129, false, (2975930724353/5500000000000)⟩, ⟨249, false, (377581033493/500000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨239, false, (146947/200000)⟩, ⟨235, false, (146947/200000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨45, false, (615119227029/1000000000000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨34, false, (784025408987/1000000000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3680821143/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 21, 23, 25, 27, 28, 29, 30, 31, 35, 36, 38, 43, 44, 47, 48, 50, 54, 55, 63, 64, 67, 68, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [65, 68, 25, 32, 6, 33, 45], ⟨279, true, (160023/1000000)⟩⟩, ⟨.polynomial 16, [19, 66, 55, 22, 74, 16, 42], ⟨17, true, (10777/62500)⟩⟩, ⟨.polynomial 18, [60, 64, 54, 11, 36, 66, 39], ⟨256, true, (4839/40000)⟩⟩, ⟨.polynomial 20, [13, 2, 73, 19, 23, 65, 54], ⟨367, true, (47541/250000)⟩⟩, ⟨.polynomial 74, [76, 3, 74, 18, 2, 66, 55], ⟨167, true, (132303/1000000)⟩⟩, ⟨.polynomial 22, [75, 18, 38, 67, 74, 4, 56], ⟨678, true, (188551/1000000)⟩⟩, ⟨.polynomial 23, [28, 63, 79, 22, 84, 65, 54], ⟨247, true, (189761/1000000)⟩⟩, ⟨.polynomial 24, [28, 64, 72, 82, 85, 41, 49], ⟨57, true, (4907/25000)⟩⟩]
def state14 : List Endpoint := [⟨57, true, (4907/25000)⟩, ⟨247, true, (189761/1000000)⟩, ⟨678, true, (188551/1000000)⟩, ⟨167, true, (132303/1000000)⟩, ⟨367, true, (47541/250000)⟩, ⟨256, true, (4839/40000)⟩, ⟨17, true, (10777/62500)⟩, ⟨279, true, (160023/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [86, 43, 41, 24, 40, 65, 56], ⟨278, true, (617/2500)⟩⟩, ⟨.polynomial 76, [21, 66, 40, 68, 62, 43, 36], ⟨457, true, (35507/250000)⟩⟩, ⟨.polynomial 77, [71, 15, 67, 22, 69, 41, 38], ⟨479, true, (72527/500000)⟩⟩, ⟨.polynomial 78, [77, 36, 15, 76, 25, 1, 50], ⟨157, true, (176677/1000000)⟩⟩, ⟨.polynomial 28, [46, 82, 14, 8, 87, 43, 61], ⟨679, true, (133231/1000000)⟩⟩, ⟨.polynomial 29, [16, 37, 30, 70, 89, 38, 62], ⟨789, true, (58543/500000)⟩⟩, ⟨.polynomial 31, [24, 84, 10], ⟨37, true, (37877/100000)⟩⟩, ⟨.polynomial 79, [0, 39, 72], ⟨39, true, (353507/500000)⟩⟩]
def state15 : List Endpoint := [⟨39, true, (353507/500000)⟩, ⟨37, true, (37877/100000)⟩, ⟨789, true, (58543/500000)⟩, ⟨679, true, (133231/1000000)⟩, ⟨157, true, (176677/1000000)⟩, ⟨479, true, (72527/500000)⟩, ⟨457, true, (35507/250000)⟩, ⟨278, true, (617/2500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 32, [89, 14, 70], ⟨14, true, (11201/31250)⟩⟩, ⟨.polynomial 34, [9, 62, 46], ⟨78, false, (62467/125000)⟩⟩, ⟨.polynomial 34, [10, 51, 47], ⟨58, true, (178141/250000)⟩⟩, ⟨.polynomial 35, [89, 88, 13], ⟨78, true, (374551/1000000)⟩⟩, ⟨.polynomial 80, [0, 44, 6], ⟨89, true, (726881/1000000)⟩⟩, ⟨.polynomial 36, [22, 20, 78], ⟨239, true, (60671/125000)⟩⟩, ⟨.polynomial 37, [15, 21, 11], ⟨249, true, (247419/500000)⟩⟩, ⟨.polynomial 81, [88, 14, 52], ⟨258, true, (258617/500000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (258617/500000)⟩, ⟨249, true, (247419/500000)⟩, ⟨239, true, (60671/125000)⟩, ⟨89, true, (726881/1000000)⟩, ⟨78, true, (374551/1000000)⟩, ⟨58, true, (178141/250000)⟩, ⟨78, false, (62467/125000)⟩, ⟨14, true, (11201/31250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [88, 87, 19], ⟨127, true, (318303/1000000)⟩⟩, ⟨.polynomial 38, [89, 87, 25], ⟨129, true, (359597/1000000)⟩⟩, ⟨.polynomial 40, [22, 83, 13], ⟨369, true, (83279/200000)⟩⟩, ⟨.polynomial 41, [17, 80, 58], ⟨456, true, (345983/1000000)⟩⟩, ⟨.polynomial 43, [22, 15, 14], ⟨689, true, (109717/250000)⟩⟩, ⟨.polynomial 44, [107, 11], ⟨28, true, (35677/250000)⟩⟩, ⟨.polynomial 46, [13, 77], ⟨15, true, (14291/100000)⟩⟩, ⟨.polynomial 47, [5, 61], ⟨179, true, (22879/125000)⟩⟩]
def state17 : List Endpoint := [⟨179, true, (22879/125000)⟩, ⟨15, true, (14291/100000)⟩, ⟨28, true, (35677/250000)⟩, ⟨689, true, (109717/250000)⟩, ⟨456, true, (345983/1000000)⟩, ⟨369, true, (83279/200000)⟩, ⟨129, true, (359597/1000000)⟩, ⟨127, true, (318303/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨179, true, (22879/125000)⟩, ⟨15, true, (14291/100000)⟩, ⟨28, true, (35677/250000)⟩, ⟨689, true, (109717/250000)⟩, ⟨456, true, (345983/1000000)⟩, ⟨369, true, (83279/200000)⟩, ⟨129, true, (359597/1000000)⟩, ⟨127, true, (318303/1000000)⟩, ⟨258, true, (258617/500000)⟩, ⟨249, true, (247419/500000)⟩, ⟨239, true, (60671/125000)⟩, ⟨89, true, (726881/1000000)⟩, ⟨78, true, (374551/1000000)⟩, ⟨58, true, (178141/250000)⟩, ⟨14, true, (11201/31250)⟩, ⟨39, true, (353507/500000)⟩, ⟨37, true, (37877/100000)⟩, ⟨789, true, (58543/500000)⟩, ⟨157, true, (176677/1000000)⟩, ⟨57, true, (4907/25000)⟩, ⟨247, true, (189761/1000000)⟩, ⟨678, true, (188551/1000000)⟩, ⟨367, true, (47541/250000)⟩, ⟨256, true, (4839/40000)⟩, ⟨279, true, (160023/1000000)⟩, ⟨59, true, (123461/1000000)⟩, ⟨358, true, (21509/200000)⟩, ⟨259, true, (90991/500000)⟩, ⟨589, true, (31083/250000)⟩, ⟨138, true, (136907/1000000)⟩, ⟨36, true, (47803/500000)⟩, ⟨69, true, (172737/1000000)⟩, ⟨37, false, (502203/1000000)⟩, ⟨347, false, (20297/50000)⟩, ⟨79, true, (58811/250000)⟩, ⟨579, true, (10077/100000)⟩, ⟨27, false, (39257/100000)⟩, ⟨356, false, (147883/250000)⟩, ⟨359, true, (162159/1000000)⟩, ⟨389, true, (12193/100000)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨129, false, (2975930724353/5500000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨235, false, (146947/200000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨45, false, (615119227029/1000000000000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨34, false, (784025408987/1000000000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 24, 25, 26, 28, 29, 31, 34, 35, 38, 39, 40, 42, 43, 51, 55, 56, 57, 58, 60, 66, 67, 68, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 83, [4, 37], ⟨345, true, (36481/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [37, 64, 70, 78, 26, 28, 36], ⟨569, true, (15673/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [38, 65, 71, 79, 72, 8, 2], ⟨169, true, (35497/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 65, 34, 80, 22, 68, 38], ⟨567, true, (7171/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [36, 26, 73, 34, 5, 63, 22], ⟨156, true, (233769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [54, 63, 39, 21, 80, 43], ⟨357, true, (474/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 64, 40, 22, 19, 32, 34], ⟨578, true, (45739/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [53, 0, 19, 26, 53], ⟨78, false, (247107/500000)⟩⟩]
def state18 : List Endpoint := [⟨78, false, (247107/500000)⟩, ⟨578, true, (45739/250000)⟩, ⟨357, true, (474/3125)⟩, ⟨156, true, (233769/1000000)⟩, ⟨567, true, (7171/62500)⟩, ⟨169, true, (35497/200000)⟩, ⟨569, true, (15673/125000)⟩, ⟨345, true, (36481/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,8, false⟩, [54, 1, 20, 27, 10, 16], ⟨278, true, (251691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [55, 2, 21, 28, 59, 35], ⟨357, false, (276347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,9, true⟩, [56, 3, 22, 29, 59, 48, 49], ⟨379, false, (2981/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [57, 4, 23, 30, 57], ⟨578, false, (302619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [58, 5, 24, 31, 57, 40], ⟨789, false, (31163/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 34, 81, 82, 32, 26], ⟨56, true, (10689/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [6, 35, 82, 83, 48, 25], ⟨69, true, (3621/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,4, true⟩, [7, 36, 83, 84, 66, 48, 76], ⟨346, false, (273921/500000)⟩⟩]
def state19 : List Endpoint := [⟨346, false, (273921/500000)⟩, ⟨69, true, (3621/20000)⟩, ⟨56, true, (10689/62500)⟩, ⟨789, false, (31163/125000)⟩, ⟨578, false, (302619/1000000)⟩, ⟨379, false, (2981/15625)⟩, ⟨357, false, (276347/1000000)⟩, ⟨278, true, (251691/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [8, 37, 84, 85, 66, 6, 42], ⟨356, false, (286349/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [9, 38, 85, 86, 66, 6, 56], ⟨369, false, (530861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [10, 39, 86, 87, 64, 6], ⟨568, false, (601669/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, true⟩, [11, 40, 87, 88, 64, 6], ⟨689, false, (147909/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [65, 23, 5, 88, 94, 35], ⟨36, true, (98037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 38, 55, 33, 99, 88, 31], ⟨237, true, (130627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [66, 16, 87, 0, 84, 27, 20], ⟨679, true, (145449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 78, 30, 43, 50, 79, 76], ⟨579, true, (102997/1000000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (102997/1000000)⟩, ⟨679, true, (145449/1000000)⟩, ⟨237, true, (130627/500000)⟩, ⟨36, true, (98037/1000000)⟩, ⟨689, false, (147909/250000)⟩, ⟨568, false, (601669/1000000)⟩, ⟨369, false, (530861/1000000)⟩, ⟨356, false, (286349/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨579, true, (102997/1000000)⟩, ⟨679, true, (145449/1000000)⟩, ⟨237, true, (130627/500000)⟩, ⟨36, true, (98037/1000000)⟩, ⟨689, false, (147909/250000)⟩, ⟨568, false, (601669/1000000)⟩, ⟨369, false, (530861/1000000)⟩, ⟨356, false, (286349/500000)⟩, ⟨346, false, (273921/500000)⟩, ⟨69, true, (3621/20000)⟩, ⟨56, true, (10689/62500)⟩, ⟨278, true, (251691/1000000)⟩, ⟨578, true, (45739/250000)⟩, ⟨357, true, (474/3125)⟩, ⟨156, true, (233769/1000000)⟩, ⟨567, true, (7171/62500)⟩, ⟨169, true, (35497/200000)⟩, ⟨345, true, (36481/250000)⟩, ⟨15, true, (14291/100000)⟩, ⟨28, true, (35677/250000)⟩, ⟨456, true, (345983/1000000)⟩, ⟨249, true, (247419/500000)⟩, ⟨89, true, (726881/1000000)⟩, ⟨78, true, (374551/1000000)⟩, ⟨14, true, (11201/31250)⟩, ⟨37, true, (37877/100000)⟩, ⟨789, true, (58543/500000)⟩, ⟨57, true, (4907/25000)⟩, ⟨247, true, (189761/1000000)⟩, ⟨678, true, (188551/1000000)⟩, ⟨367, true, (47541/250000)⟩, ⟨256, true, (4839/40000)⟩, ⟨279, true, (160023/1000000)⟩, ⟨59, true, (123461/1000000)⟩, ⟨138, true, (136907/1000000)⟩, ⟨389, true, (12193/100000)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨129, false, (2975930724353/5500000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨45, false, (615119227029/1000000000000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 17, 18, 19, 20, 21, 23, 25, 26, 28, 33, 35, 36, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 53, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [37, 16, 56, 58, 60, 21], ⟨246, true, (12771/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [38, 17, 57, 59, 62, 35, 36], ⟨368, true, (105519/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [8, 3, 54, 32, 8], ⟨367, false, (73103/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [9, 4, 55, 33, 20, 23, 53], ⟨457, true, (151819/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 6,8, true⟩, [10, 5, 56, 34, 2, 8], ⟨678, false, (148489/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [10, 34, 17, 20, 38, 14, 27], ⟨79, true, (128021/500000)⟩⟩, ⟨.polynomial 48, [75, 72, 5], ⟨24, true, (6099/15625)⟩⟩, ⟨.polynomial 49, [76, 17, 38], ⟨25, true, (384999/1000000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (384999/1000000)⟩, ⟨24, true, (6099/15625)⟩, ⟨79, true, (128021/500000)⟩, ⟨678, false, (148489/500000)⟩, ⟨457, true, (151819/1000000)⟩, ⟨367, false, (73103/250000)⟩, ⟨368, true, (105519/1000000)⟩, ⟨246, true, (12771/62500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 84, [33, 35, 21], ⟨35, true, (72673/100000)⟩⟩, ⟨.polynomial 50, [12, 72, 39], ⟨37, true, (381201/1000000)⟩⟩, ⟨.polynomial 51, [0, 4, 62], ⟨39, true, (730243/1000000)⟩⟩, ⟨.polynomial 51, [55, 5, 63], ⟨37, false, (96281/200000)⟩⟩, ⟨.polynomial 52, [77, 39, 8], ⟨45, true, (441099/1000000)⟩⟩, ⟨.polynomial 55, [40, 36, 25], ⟨58, true, (753787/1000000)⟩⟩, ⟨.polynomial 85, [37, 8, 40], ⟨89, true, (747679/1000000)⟩⟩, ⟨.polynomial 1, [17, 47, 67], ⟨239, true, (514277/1000000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (514277/1000000)⟩, ⟨89, true, (747679/1000000)⟩, ⟨58, true, (753787/1000000)⟩, ⟨45, true, (441099/1000000)⟩, ⟨37, false, (96281/200000)⟩, ⟨39, true, (730243/1000000)⟩, ⟨37, true, (381201/1000000)⟩, ⟨35, true, (72673/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [44, 75, 12], ⟨245, true, (21729/50000)⟩⟩, ⟨.polynomial 58, [48, 75, 31], ⟨125, true, (6996/15625)⟩⟩, ⟨.polynomial 59, [76, 74, 34], ⟨129, true, (72697/200000)⟩⟩, ⟨.polynomial 60, [30, 51, 45], ⟨289, true, (661/1250)⟩⟩, ⟨.polynomial 86, [33, 50, 35], ⟨356, true, (22829/50000)⟩⟩, ⟨.polynomial 87, [51, 73, 22], ⟨369, true, (428613/1000000)⟩⟩, ⟨.polynomial 61, [18, 70, 37], ⟨456, true, (71911/200000)⟩⟩, ⟨.polynomial 88, [38, 35, 52], ⟨568, true, (486243/1000000)⟩⟩]
def state23 : List Endpoint := [⟨568, true, (486243/1000000)⟩, ⟨456, true, (71911/200000)⟩, ⟨369, true, (428613/1000000)⟩, ⟨356, true, (22829/50000)⟩, ⟨289, true, (661/1250)⟩, ⟨129, true, (72697/200000)⟩, ⟨125, true, (6996/15625)⟩, ⟨245, true, (21729/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [15, 87, 27, 51, 12], ⟨56, true, (45091/250000)⟩⟩, ⟨.polynomial 63, [16, 87, 92, 0, 66], ⟨36, true, (2001/20000)⟩⟩, ⟨.polynomial 64, [0, 20, 15, 89, 14], ⟨69, true, (48571/250000)⟩⟩, ⟨.polynomial 65, [94, 0, 16, 89, 67], ⟨36, true, (102173/1000000)⟩⟩, ⟨.polynomial 89, [83, 6, 82, 26, 36], ⟨389, true, (127239/1000000)⟩⟩, ⟨.polynomial 67, [16, 76, 47, 79, 65], ⟨59, true, (129469/1000000)⟩⟩, ⟨.polynomial 6, [16, 80, 0, 81, 73], ⟨589, true, (133539/1000000)⟩⟩, ⟨.polynomial 7, [14, 78, 13, 81, 67], ⟨259, true, (97801/500000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (97801/500000)⟩, ⟨589, true, (133539/1000000)⟩, ⟨59, true, (129469/1000000)⟩, ⟨389, true, (127239/1000000)⟩, ⟨36, true, (102173/1000000)⟩, ⟨69, true, (48571/250000)⟩, ⟨36, true, (2001/20000)⟩, ⟨56, true, (45091/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨259, true, (97801/500000)⟩, ⟨589, true, (133539/1000000)⟩, ⟨389, true, (127239/1000000)⟩, ⟨36, true, (102173/1000000)⟩, ⟨69, true, (48571/250000)⟩, ⟨568, true, (486243/1000000)⟩, ⟨456, true, (71911/200000)⟩, ⟨356, true, (22829/50000)⟩, ⟨289, true, (661/1250)⟩, ⟨129, true, (72697/200000)⟩, ⟨125, true, (6996/15625)⟩, ⟨239, true, (514277/1000000)⟩, ⟨89, true, (747679/1000000)⟩, ⟨58, true, (753787/1000000)⟩, ⟨39, true, (730243/1000000)⟩, ⟨37, true, (381201/1000000)⟩, ⟨25, true, (384999/1000000)⟩, ⟨24, true, (6099/15625)⟩, ⟨678, false, (148489/500000)⟩, ⟨367, false, (73103/250000)⟩, ⟨368, true, (105519/1000000)⟩, ⟨579, true, (102997/1000000)⟩, ⟨568, false, (601669/1000000)⟩, ⟨369, false, (530861/1000000)⟩, ⟨356, false, (286349/500000)⟩, ⟨156, true, (233769/1000000)⟩, ⟨567, true, (7171/62500)⟩, ⟨345, true, (36481/250000)⟩, ⟨28, true, (35677/250000)⟩, ⟨78, true, (374551/1000000)⟩, ⟨14, true, (11201/31250)⟩, ⟨145, false, (419504346453/1000000000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨245, false, (612534633597/1000000000000)⟩, ⟨89, false, (17469/20000)⟩, ⟨58, false, (17469/20000)⟩, ⟨48, false, (21911/31250)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (299420143959/500000000000)⟩, ⟨349, true, (1555668789693/5500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 3, 4, 5, 8, 9, 11, 12, 13, 14, 16, 17, 18, 21, 22, 24, 25, 27, 29, 30, 32, 37, 38, 39, 46, 47, 49, 51, 55, 56, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 8, [27, 40, 45, 42, 31], ⟨359, true, (82553/500000)⟩⟩, ⟨.polynomial 68, [7, 41, 43, 26, 32], ⟨569, true, (65767/500000)⟩⟩, ⟨.polynomial 90, [5, 28, 55, 9, 21], ⟨56, true, (185303/1000000)⟩⟩, ⟨.polynomial 91, [0, 23, 55, 10, 25], ⟨36, true, (103071/1000000)⟩⟩, ⟨.polynomial 92, [57, 9, 56, 30, 22], ⟨56, true, (188199/1000000)⟩⟩, ⟨.polynomial 9, [61, 48, 18, 52, 41], ⟨358, true, (7159/62500)⟩⟩, ⟨.polynomial 73, [57, 18, 27, 34, 6, 35, 41], ⟨279, true, (90157/500000)⟩⟩, ⟨.polynomial 14, [28, 63, 51, 20, 6, 36, 41], ⟨357, true, (82003/500000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (82003/500000)⟩, ⟨279, true, (90157/500000)⟩, ⟨358, true, (7159/62500)⟩, ⟨56, true, (188199/1000000)⟩, ⟨36, true, (103071/1000000)⟩, ⟨56, true, (185303/1000000)⟩, ⟨569, true, (65767/500000)⟩, ⟨359, true, (82553/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 16, [38, 59, 49, 24, 63, 18, 41], ⟨17, true, (180853/1000000)⟩⟩, ⟨.polynomial 20, [5, 2, 62, 20, 24, 57, 48], ⟨367, true, (26799/125000)⟩⟩, ⟨.polynomial 74, [64, 3, 63, 19, 1, 58, 49], ⟨167, true, (1773/12500)⟩⟩, ⟨.polynomial 22, [64, 19, 40, 59, 63, 4, 50], ⟨678, true, (212111/1000000)⟩⟩, ⟨.polynomial 23, [29, 56, 67, 23, 69, 58, 49], ⟨247, true, (49083/250000)⟩⟩, ⟨.polynomial 93, [8, 57, 39, 27, 66, 12, 36], ⟨57, true, (219723/1000000)⟩⟩, ⟨.polynomial 26, [0, 16, 43, 13, 27, 58, 51], ⟨578, true, (192547/1000000)⟩⟩, ⟨.polynomial 94, [30, 13, 59, 10, 29, 41, 39], ⟨79, true, (66103/250000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (66103/250000)⟩, ⟨578, true, (192547/1000000)⟩, ⟨57, true, (219723/1000000)⟩, ⟨247, true, (49083/250000)⟩, ⟨678, true, (212111/1000000)⟩, ⟨167, true, (1773/12500)⟩, ⟨367, true, (26799/125000)⟩, ⟨17, true, (180853/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨79, true, (66103/250000)⟩, ⟨578, true, (192547/1000000)⟩, ⟨57, true, (219723/1000000)⟩, ⟨247, true, (49083/250000)⟩, ⟨678, true, (212111/1000000)⟩, ⟨167, true, (1773/12500)⟩, ⟨367, true, (26799/125000)⟩, ⟨357, true, (82003/500000)⟩, ⟨358, true, (7159/62500)⟩, ⟨36, true, (103071/1000000)⟩, ⟨359, true, (82553/500000)⟩, ⟨259, true, (97801/500000)⟩, ⟨589, true, (133539/1000000)⟩, ⟨389, true, (127239/1000000)⟩, ⟨69, true, (48571/250000)⟩, ⟨58, true, (753787/1000000)⟩, ⟨37, true, (381201/1000000)⟩, ⟨579, true, (102997/1000000)⟩, ⟨78, true, (374551/1000000)⟩, ⟨124, false, (413851/500000)⟩, ⟨58, false, (17469/20000)⟩, ⟨39, false, (182698301707/220000000000)⟩, ⟨35, false, (867373/1000000)⟩, ⟨29, false, (5226436567549/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨38, true, (219587029/2000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 18, 20, 29, 31, 37, 45, 48, 51, 53, 54, 55, 56, 57, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [8, 0, 15, 27, 34, 17, 22], ⟨789, true, (16097/125000)⟩⟩, ⟨.polynomial 30, [17, 3, 8], ⟨35, true, (76493/100000)⟩⟩, ⟨.polynomial 31, [11, 35, 8], ⟨37, true, (410463/1000000)⟩⟩, ⟨.polynomial 79, [0, 24, 30], ⟨79, false, (40873/125000)⟩⟩, ⟨.polynomial 34, [6, 22, 5], ⟨58, true, (786821/1000000)⟩⟩, ⟨.polynomial 35, [38, 37, 9], ⟨78, true, (398111/1000000)⟩⟩, ⟨.polynomial 80, [0, 6, 5], ⟨89, true, (791299/1000000)⟩⟩, ⟨.polynomial 82, [37, 36, 12], ⟨127, true, (2049/6250)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (2049/6250)⟩, ⟨89, true, (791299/1000000)⟩, ⟨78, true, (398111/1000000)⟩, ⟨58, true, (786821/1000000)⟩, ⟨79, false, (40873/125000)⟩, ⟨37, true, (410463/1000000)⟩, ⟨35, true, (76493/100000)⟩, ⟨789, true, (16097/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [31, 36, 22, 43, 10, 39, 25], ⟨567, true, (1497/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [30, 36, 9, 6, 7, 19], ⟨357, true, (167269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [31, 37, 10, 7, 5, 18, 22], ⟨578, true, (199219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [32, 38, 11, 8, 4, 24], ⟨789, true, (16141/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [32, 1, 6, 14, 32], ⟨78, false, (113627/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [33, 2, 7, 15, 35, 21], ⟨357, false, (3516/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [1, 18, 46, 47, 36, 0, 22], ⟨356, false, (535021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [2, 19, 47, 48, 11, 3], ⟨679, false, (667/4000)⟩⟩]
def state28 : List Endpoint := [⟨679, false, (667/4000)⟩, ⟨356, false, (535021/1000000)⟩, ⟨357, false, (3516/15625)⟩, ⟨78, false, (113627/250000)⟩, ⟨789, true, (16141/125000)⟩, ⟨578, true, (199219/1000000)⟩, ⟨357, true, (167269/1000000)⟩, ⟨567, true, (1497/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨679, false, (667/4000)⟩, ⟨356, false, (535021/1000000)⟩, ⟨357, true, (167269/1000000)⟩, ⟨567, true, (1497/12500)⟩, ⟨127, true, (2049/6250)⟩, ⟨247, true, (49083/250000)⟩, ⟨367, true, (26799/125000)⟩, ⟨259, true, (97801/500000)⟩, ⟨124, false, (413851/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 6, 7, 8, 19, 22, 27, 35, 40, 41, 42, 43] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [8, 10, 4, 5, 7, 11, 9], ⟨579, true, (6533/62500)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (6533/62500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨356, false, (535021/1000000)⟩, ⟨567, true, (1497/12500)⟩, ⟨367, true, (26799/125000)⟩, ⟨357, true, (167269/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨579, true, (6533/62500)⟩, ⟨679, false, (667/4000)⟩]
def zeroTest : BaryTest := ⟨(3,5,6),7,7,9,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-1387927/14079500000) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate29 (⟨356, false, (535021/1000000)⟩) (by decide +kernel), hstate29 (⟨567, true, (1497/12500)⟩) (by decide +kernel), hstate29 (⟨367, true, (26799/125000)⟩) (by decide +kernel), hstate29 (⟨357, true, (167269/1000000)⟩) (by decide +kernel), hstate29 (⟨379, true, (93/1000)⟩) (by decide +kernel), hstate29 (⟨579, true, (6533/62500)⟩) (by decide +kernel), hstate29 (⟨679, false, (667/4000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmpm
