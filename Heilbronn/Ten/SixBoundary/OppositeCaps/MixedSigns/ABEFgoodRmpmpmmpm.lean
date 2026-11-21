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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRmpmpm

/-! The scalar contradiction of the AB/EF route Rmpmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmpm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23293390923567/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5828296410996567/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-36855948748093/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((100905893369/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((36669878551353/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3849791460661/276100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht6 (by rfl)
  let tb19 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht14 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,9) false (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6101507877911/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6101507877911/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (105496209/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((105496209/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5214749611101/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5214749611101/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(1,[237, 69]), (-1,[379, 26]), (-1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (-1,[127, 349]), (1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(1,[367, 149]), (-1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 9 2 3 5 7
def clause : Clause := [[(1,[235, 179]), (-1,[357, 129]), (-1,[257, 139]), (-1,[237, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (-1,[579, 28]), (1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 9 0 4 1 6
def clause : Clause := [[(-1,[14, 369]), (1,[146, 39]), (-1,[16, 349]), (-1,[46, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 9 0 3 6 7
def clause : Clause := [[(-1,[36, 179]), (-1,[367, 19]), (-1,[67, 139]), (1,[37, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def terms : SignedPoly := earSupportTerms (3,0,1,7,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 5 6 0 7 8 9
def clause : Clause := [[(-1,[78, 569]), (-1,[789, 56]), (-1,[89, 567]), (1,[79, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C105.terms (by
      have h := p.upper_area.1
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C106.terms (by
      have h := p.upper_area.2
      norm_num [C106.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 0 1 7 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 78, 49], ⟨69, false, (368683/1000000)⟩⟩, ⟨.polynomial 1, [2, 30, 27], ⟨179, false, (344911/1000000)⟩⟩, ⟨.polynomial 2, [78, 66, 77, 69, 16], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [74, 63, 72, 65, 15], ⟨69, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [84, 45, 80, 61, 12], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [0, 48, 77, 49, 22], ⟨389, true, (101989/1000000)⟩⟩, ⟨.polynomial 6, [82, 40, 79, 46, 20], ⟨357, true, (107811/1000000)⟩⟩, ⟨.polynomial 7, [66, 51, 64, 52, 16], ⟨138, true, (100951/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (100951/1000000)⟩, ⟨357, true, (107811/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨69, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨69, false, (368683/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 34, 51, 37, 9], ⟨347, true, (57091/500000)⟩⟩, ⟨.polynomial 9, [88, 2, 85, 63, 17], ⟨57, true, (125661/1000000)⟩⟩, ⟨.polynomial 10, [86, 40, 77, 56, 23], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 11, [79, 41, 78, 42, 24], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 12, [87, 40, 76, 57, 15], ⟨14, true, (171769/1000000)⟩⟩, ⟨.polynomial 13, [68, 52, 66, 58, 20], ⟨146, true, (64219/500000)⟩⟩, ⟨.polynomial 14, [85, 35, 76, 41, 13], ⟨468, true, (28151/200000)⟩⟩, ⟨.polynomial 15, [10, 46, 83, 59, 27], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨468, true, (28151/200000)⟩, ⟨146, true, (64219/500000)⟩, ⟨14, true, (171769/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨57, true, (125661/1000000)⟩, ⟨347, true, (57091/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 44, 80, 59, 19], ⟨49, true, (309517/1000000)⟩⟩, ⟨.polynomial 17, [89, 42, 81, 6, 20], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 18, [69, 41, 66, 43, 16], ⟨259, true, (6269/62500)⟩⟩, ⟨.polynomial 19, [73, 91, 42, 99, 0, 92, 35], ⟨279, true, (14429/125000)⟩⟩, ⟨.polynomial 20, [73, 3, 69, 7, 71, 91, 39], ⟨169, true, (102473/1000000)⟩⟩, ⟨.polynomial 21, [66, 11, 50, 97, 12, 18, 34], ⟨137, true, (191041/1000000)⟩⟩, ⟨.polynomial 22, [56, 100, 2, 96, 78, 85, 21], ⟨237, true, (61477/500000)⟩⟩, ⟨.polynomial 23, [50, 18, 59, 93, 66, 85, 33], ⟨346, true, (57/400)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (57/400)⟩, ⟨237, true, (61477/500000)⟩, ⟨137, true, (191041/1000000)⟩, ⟨169, true, (102473/1000000)⟩, ⟨279, true, (14429/125000)⟩, ⟨259, true, (6269/62500)⟩, ⟨59, true, (10839/100000)⟩, ⟨49, true, (309517/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [63, 84, 61, 88, 16, 20, 38], ⟨168, true, (20331/200000)⟩⟩, ⟨.polynomial 25, [98, 6, 59, 104, 97, 79, 33], ⟨79, true, (78669/500000)⟩⟩, ⟨.polynomial 26, [102, 75, 15, 104, 8, 84, 40], ⟨256, true, (20223/200000)⟩⟩, ⟨.polynomial 27, [72, 76, 55, 85, 70, 80, 30], ⟨246, true, (6273/50000)⟩⟩, ⟨.polynomial 28, [17, 105, 10, 5, 100, 82, 44], ⟨279, true, (61957/500000)⟩⟩, ⟨.polynomial 29, [92, 76, 90, 78, 91, 0, 47], ⟨678, true, (28583/250000)⟩⟩, ⟨.polynomial 30, [109, 64, 84, 102, 107, 19, 36], ⟨57, true, (160999/1000000)⟩⟩, ⟨.polynomial 31, [0, 25, 92, 20, 99, 65, 45], ⟨578, true, (66543/500000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (66543/500000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨678, true, (28583/250000)⟩, ⟨279, true, (61957/500000)⟩, ⟨246, true, (6273/50000)⟩, ⟨256, true, (20223/200000)⟩, ⟨79, true, (78669/500000)⟩, ⟨168, true, (20331/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 66, 61, 88, 84, 75, 35], ⟨247, true, (941/5000)⟩⟩, ⟨.polynomial 33, [67, 88, 4, 78, 89, 62, 34], ⟨237, true, (29251/125000)⟩⟩, ⟨.polynomial 34, [88, 62, 57, 89, 15, 63, 36], ⟨279, true, (14107/100000)⟩⟩, ⟨.polynomial 35, [58, 80, 69, 68, 24, 64, 36], ⟨357, true, (36199/250000)⟩⟩, ⟨.polynomial 36, [58, 81, 70, 22, 72, 65, 37], ⟨367, true, (147993/1000000)⟩⟩, ⟨.polynomial 37, [112, 63, 101, 28, 109, 66, 40], ⟨47, true, (146533/1000000)⟩⟩, ⟨.polynomial 38, [97, 61, 76, 92, 89, 2, 44], ⟨157, true, (122567/1000000)⟩⟩, ⟨.polynomial 39, [70, 104, 107, 68, 109, 0, 52], ⟨178, true, (155633/1000000)⟩⟩]
def state4 : List Endpoint := [⟨178, true, (155633/1000000)⟩, ⟨157, true, (122567/1000000)⟩, ⟨47, true, (146533/1000000)⟩, ⟨367, true, (147993/1000000)⟩, ⟨357, true, (36199/250000)⟩, ⟨279, true, (14107/100000)⟩, ⟨237, true, (29251/125000)⟩, ⟨247, true, (941/5000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨178, true, (155633/1000000)⟩, ⟨157, true, (122567/1000000)⟩, ⟨47, true, (146533/1000000)⟩, ⟨367, true, (147993/1000000)⟩, ⟨357, true, (36199/250000)⟩, ⟨279, true, (14107/100000)⟩, ⟨237, true, (29251/125000)⟩, ⟨247, true, (941/5000)⟩, ⟨578, true, (66543/500000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨678, true, (28583/250000)⟩, ⟨246, true, (6273/50000)⟩, ⟨256, true, (20223/200000)⟩, ⟨79, true, (78669/500000)⟩, ⟨168, true, (20331/200000)⟩, ⟨346, true, (57/400)⟩, ⟨137, true, (191041/1000000)⟩, ⟨169, true, (102473/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨468, true, (28151/200000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨69, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 28, 29, 32, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 69, 70, 71, 72, 74, 75, 78, 79, 82, 83, 84, 85, 86, 89, 90, 91, 93, 94, 95, 97, 99, 100, 102, 103, 104, 105, 106, 108, 111, 112, 114, 115, 116, 117, 118, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [4, 67, 69, 58, 6, 50, 35], ⟨179, true, (11701/100000)⟩⟩, ⟨.polynomial 41, [61, 76, 28, 4, 84, 50, 44], ⟨167, true, (47109/500000)⟩⟩, ⟨.polynomial 42, [24, 77, 20, 5, 83, 51, 45], ⟨679, true, (25907/250000)⟩⟩, ⟨.polynomial 43, [22, 16, 82, 59, 28, 51, 46], ⟨789, true, (101491/1000000)⟩⟩, ⟨.polynomial 44, [90, 30, 69], ⟨29, true, (306173/1000000)⟩⟩, ⟨.polynomial 45, [87, 85, 20], ⟨34, true, (657/2000)⟩⟩, ⟨.polynomial 46, [49, 15, 10], ⟨37, false, (5707/10000)⟩⟩, ⟨.polynomial 47, [89, 82, 10], ⟨37, true, (333993/1000000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (333993/1000000)⟩, ⟨37, false, (5707/10000)⟩, ⟨34, true, (657/2000)⟩, ⟨29, true, (306173/1000000)⟩, ⟨789, true, (101491/1000000)⟩, ⟨679, true, (25907/250000)⟩, ⟨167, true, (47109/500000)⟩, ⟨179, true, (11701/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 17, 63], ⟨45, true, (100133/250000)⟩⟩, ⟨.polynomial 49, [89, 83, 29], ⟨48, true, (65351/200000)⟩⟩, ⟨.polynomial 50, [19, 48, 18], ⟨78, false, (58241/100000)⟩⟩, ⟨.polynomial 51, [89, 85, 25], ⟨18, true, (57531/200000)⟩⟩, ⟨.polynomial 52, [87, 86, 22], ⟨78, true, (75083/250000)⟩⟩, ⟨.polynomial 53, [19, 82, 17], ⟨235, true, (117951/250000)⟩⟩, ⟨.polynomial 54, [21, 83, 69], ⟨245, true, (1871/5000)⟩⟩, ⟨.polynomial 55, [83, 81, 13], ⟨127, true, (140109/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (140109/500000)⟩, ⟨245, true, (1871/5000)⟩, ⟨235, true, (117951/250000)⟩, ⟨78, true, (75083/250000)⟩, ⟨18, true, (57531/200000)⟩, ⟨78, false, (58241/100000)⟩, ⟨48, true, (65351/200000)⟩, ⟨45, true, (100133/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [84, 81, 33], ⟨129, true, (288473/1000000)⟩⟩, ⟨.polynomial 57, [21, 20, 66], ⟨356, true, (385789/1000000)⟩⟩, ⟨.polynomial 58, [34, 74, 17], ⟨139, true, (401051/1000000)⟩⟩, ⟨.polynomial 59, [22, 75, 16], ⟨369, true, (344621/1000000)⟩⟩, ⟨.polynomial 60, [72, 71, 19], ⟨149, true, (30301/100000)⟩⟩, ⟨.polynomial 61, [21, 20, 17], ⟨189, true, (187067/500000)⟩⟩, ⟨.polynomial 62, [32, 19, 18], ⟨689, true, (319451/1000000)⟩⟩, ⟨.polynomial 63, [108, 12], ⟨28, true, (751/6250)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (751/6250)⟩, ⟨689, true, (319451/1000000)⟩, ⟨189, true, (187067/500000)⟩, ⟨149, true, (30301/100000)⟩, ⟨369, true, (344621/1000000)⟩, ⟨139, true, (401051/1000000)⟩, ⟨356, true, (385789/1000000)⟩, ⟨129, true, (288473/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [10, 57], ⟨234, true, (76789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [71, 36, 105, 111, 102, 9, 77], ⟨167, true, (118233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [71, 91, 52, 112, 20, 1, 87], ⟨346, true, (96553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 92, 53, 113, 36, 96, 75], ⟨567, true, (261/2500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [72, 1, 108, 110, 112, 19], ⟨56, true, (30397/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 11, 0, 111, 19, 91, 83], ⟨468, true, (195887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [73, 34, 39, 22, 111, 48], ⟨79, true, (8439/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 90, 109, 113, 18, 88, 31], ⟨678, true, (131041/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (131041/1000000)⟩, ⟨79, true, (8439/50000)⟩, ⟨468, true, (195887/1000000)⟩, ⟨56, true, (30397/250000)⟩, ⟨567, true, (261/2500)⟩, ⟨346, true, (96553/500000)⟩, ⟨167, true, (118233/1000000)⟩, ⟨234, true, (76789/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (131041/1000000)⟩, ⟨79, true, (8439/50000)⟩, ⟨468, true, (195887/1000000)⟩, ⟨567, true, (261/2500)⟩, ⟨167, true, (118233/1000000)⟩, ⟨234, true, (76789/500000)⟩, ⟨28, true, (751/6250)⟩, ⟨689, true, (319451/1000000)⟩, ⟨189, true, (187067/500000)⟩, ⟨149, true, (30301/100000)⟩, ⟨369, true, (344621/1000000)⟩, ⟨139, true, (401051/1000000)⟩, ⟨129, true, (288473/1000000)⟩, ⟨245, true, (1871/5000)⟩, ⟨235, true, (117951/250000)⟩, ⟨78, true, (75083/250000)⟩, ⟨18, true, (57531/200000)⟩, ⟨48, true, (65351/200000)⟩, ⟨37, true, (333993/1000000)⟩, ⟨37, false, (5707/10000)⟩, ⟨29, true, (306173/1000000)⟩, ⟨157, true, (122567/1000000)⟩, ⟨47, true, (146533/1000000)⟩, ⟨367, true, (147993/1000000)⟩, ⟨357, true, (36199/250000)⟩, ⟨279, true, (14107/100000)⟩, ⟨237, true, (29251/125000)⟩, ⟨247, true, (941/5000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨256, true, (20223/200000)⟩, ⟨168, true, (20331/200000)⟩, ⟨137, true, (191041/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 24, 25, 27, 33, 34, 35, 36, 37, 38, 39, 41, 44, 46, 48, 50, 51, 53, 54, 55, 56, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 84, 85, 86, 88, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [19, 23, 75, 81, 83, 28], ⟨56, true, (2177/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [20, 24, 76, 82, 81, 2], ⟨69, true, (35149/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [21, 25, 77, 83, 34, 37, 57], ⟨569, true, (99791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [53, 13, 1, 84, 81, 36, 37], ⟨568, true, (21467/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 64, 5, 22, 82, 37, 38], ⟨578, true, (20889/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [53, 7, 79, 84, 81, 14, 13], ⟨169, true, (7683/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 2, 80, 5, 91, 20, 77], ⟨236, true, (16649/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [54, 3, 81, 6, 57, 42, 44], ⟨369, false, (11779/20000)⟩⟩]
def state9 : List Endpoint := [⟨369, false, (11779/20000)⟩, ⟨236, true, (16649/125000)⟩, ⟨169, true, (7683/50000)⟩, ⟨578, true, (20889/125000)⟩, ⟨568, true, (21467/62500)⟩, ⟨569, true, (99791/1000000)⟩, ⟨69, true, (35149/250000)⟩, ⟨56, true, (2177/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [55, 3, 23, 36, 55], ⟨78, false, (17137/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [0, 9, 83, 84, 37, 87], ⟨56, true, (72499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [1, 10, 84, 85, 11, 83], ⟨69, true, (73159/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [55, 35, 80, 37, 31, 91, 43], ⟨79, true, (7/32)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 36, 81, 38, 24, 23, 68], ⟨179, true, (33727/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [57, 37, 82, 39, 79, 23, 10], ⟨679, true, (126187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [57, 74, 39, 40, 68, 67], ⟨27, false, (461/1000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [58, 75, 40, 41, 28, 80, 73], ⟨457, true, (26689/200000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (26689/200000)⟩, ⟨27, false, (461/1000)⟩, ⟨679, true, (126187/1000000)⟩, ⟨179, true, (33727/200000)⟩, ⟨79, true, (7/32)⟩, ⟨69, true, (73159/500000)⟩, ⟨56, true, (72499/500000)⟩, ⟨78, false, (17137/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [58, 10, 82, 84, 21, 80, 78], ⟨346, true, (209841/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 11, 83, 85, 88, 53, 54], ⟨368, true, (19153/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,9, false⟩, [59, 5, 78, 49, 80, 27], ⟨479, true, (23311/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [11, 5, 79, 42, 101, 96, 95], ⟨17, true, (132851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 41, 77, 4, 25, 34, 92], ⟨237, true, (235933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 8, 2, 78, 100, 98, 10], ⟨67, true, (102339/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 9, 3, 79, 39, 38, 95], ⟨78, true, (185627/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [62, 10, 4, 80, 87, 34], ⟨137, true, (20919/100000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (20919/100000)⟩, ⟨78, true, (185627/500000)⟩, ⟨67, true, (102339/1000000)⟩, ⟨237, true, (235933/1000000)⟩, ⟨17, true, (132851/1000000)⟩, ⟨479, true, (23311/250000)⟩, ⟨368, true, (19153/200000)⟩, ⟨346, true, (209841/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨137, true, (20919/100000)⟩, ⟨78, true, (185627/500000)⟩, ⟨67, true, (102339/1000000)⟩, ⟨237, true, (235933/1000000)⟩, ⟨17, true, (132851/1000000)⟩, ⟨479, true, (23311/250000)⟩, ⟨368, true, (19153/200000)⟩, ⟨346, true, (209841/1000000)⟩, ⟨457, true, (26689/200000)⟩, ⟨27, false, (461/1000)⟩, ⟨679, true, (126187/1000000)⟩, ⟨179, true, (33727/200000)⟩, ⟨79, true, (7/32)⟩, ⟨56, true, (72499/500000)⟩, ⟨236, true, (16649/125000)⟩, ⟨169, true, (7683/50000)⟩, ⟨578, true, (20889/125000)⟩, ⟨468, true, (195887/1000000)⟩, ⟨567, true, (261/2500)⟩, ⟨167, true, (118233/1000000)⟩, ⟨28, true, (751/6250)⟩, ⟨689, true, (319451/1000000)⟩, ⟨369, true, (344621/1000000)⟩, ⟨157, true, (122567/1000000)⟩, ⟨47, true, (146533/1000000)⟩, ⟨357, true, (36199/250000)⟩, ⟨279, true, (14107/100000)⟩, ⟨247, true, (941/5000)⟩, ⟨57, true, (160999/1000000)⟩, ⟨256, true, (20223/200000)⟩, ⟨168, true, (20331/200000)⟩, ⟨59, true, (10839/100000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨389, true, (101989/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 26, 27, 28, 30, 31, 34, 45, 46, 48, 49, 51, 52, 53, 54, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [35, 11, 5, 52, 7, 56, 22], ⟨367, true, (174189/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [36, 12, 6, 53, 59, 33, 34], ⟨378, true, (95971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [37, 13, 7, 54, 19, 32, 23], ⟨678, true, (169737/1000000)⟩⟩, ⟨.polynomial 65, [79, 16, 32], ⟨25, true, (339113/1000000)⟩⟩, ⟨.polynomial 66, [80, 6, 66], ⟨27, true, (288339/1000000)⟩⟩, ⟨.polynomial 67, [78, 76, 12], ⟨34, true, (395841/1000000)⟩⟩, ⟨.polynomial 68, [79, 8, 5], ⟨37, true, (46191/125000)⟩⟩, ⟨.polynomial 69, [53, 19, 62], ⟨37, false, (26379/50000)⟩⟩]
def state12 : List Endpoint := [⟨37, false, (26379/50000)⟩, ⟨37, true, (46191/125000)⟩, ⟨34, true, (395841/1000000)⟩, ⟨27, true, (288339/1000000)⟩, ⟨25, true, (339113/1000000)⟩, ⟨678, true, (169737/1000000)⟩, ⟨378, true, (95971/1000000)⟩, ⟨367, true, (174189/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [32, 36, 16], ⟨45, true, (440977/1000000)⟩⟩, ⟨.polynomial 71, [80, 77, 26], ⟨48, true, (381887/1000000)⟩⟩, ⟨.polynomial 72, [38, 11, 26], ⟨58, true, (139873/200000)⟩⟩, ⟨.polynomial 73, [25, 74, 67], ⟨123, true, (39899/125000)⟩⟩, ⟨.polynomial 74, [15, 38, 67], ⟨239, true, (470003/1000000)⟩⟩, ⟨.polynomial 75, [40, 39, 18], ⟨249, true, (211257/500000)⟩⟩, ⟨.polynomial 76, [77, 75, 29], ⟨129, true, (16983/50000)⟩⟩, ⟨.polynomial 77, [40, 14, 33], ⟨356, true, (84677/200000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (84677/200000)⟩, ⟨129, true, (16983/50000)⟩, ⟨249, true, (211257/500000)⟩, ⟨239, true, (470003/1000000)⟩, ⟨123, true, (39899/125000)⟩, ⟨58, true, (139873/200000)⟩, ⟨48, true, (381887/1000000)⟩, ⟨45, true, (440977/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [16, 71, 27], ⟨139, true, (18833/40000)⟩⟩, ⟨.polynomial 79, [16, 72, 27], ⟨369, true, (12293/31250)⟩⟩, ⟨.polynomial 80, [26, 70, 41], ⟨145, true, (87253/250000)⟩⟩, ⟨.polynomial 1, [71, 24, 30], ⟨149, true, (354879/1000000)⟩⟩, ⟨.polynomial 81, [38, 36, 17], ⟨568, true, (441249/1000000)⟩⟩, ⟨.polynomial 82, [96, 23, 94, 49, 13], ⟨56, true, (163001/1000000)⟩⟩, ⟨.polynomial 83, [95, 34, 94, 24, 14], ⟨69, true, (173181/1000000)⟩⟩, ⟨.polynomial 84, [100, 56, 95, 89, 62], ⟨38, true, (9831/100000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (9831/100000)⟩, ⟨69, true, (173181/1000000)⟩, ⟨56, true, (163001/1000000)⟩, ⟨568, true, (441249/1000000)⟩, ⟨149, true, (354879/1000000)⟩, ⟨145, true, (87253/250000)⟩, ⟨369, true, (12293/31250)⟩, ⟨139, true, (18833/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [0, 81, 96, 82, 72], ⟨389, true, (102273/1000000)⟩⟩, ⟨.polynomial 7, [13, 83, 91, 84, 66], ⟨138, true, (53307/500000)⟩⟩, ⟨.polynomial 10, [101, 79, 57, 86, 71], ⟨359, true, (5647/50000)⟩⟩, ⟨.polynomial 11, [16, 80, 58, 81, 72], ⟨589, true, (108871/1000000)⟩⟩, ⟨.polynomial 12, [102, 8, 97, 87, 65], ⟨14, true, (4049/20000)⟩⟩, ⟨.polynomial 85, [88, 40, 12, 81, 64], ⟨137, true, (221413/1000000)⟩⟩, ⟨.polynomial 15, [6, 84, 19, 88, 74], ⟨358, true, (98519/1000000)⟩⟩, ⟨.polynomial 17, [103, 82, 100, 4, 68], ⟨59, true, (108761/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (108761/1000000)⟩, ⟨358, true, (98519/1000000)⟩, ⟨137, true, (221413/1000000)⟩, ⟨14, true, (4049/20000)⟩, ⟨589, true, (108871/1000000)⟩, ⟨359, true, (5647/50000)⟩, ⟨138, true, (53307/500000)⟩, ⟨389, true, (102273/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [18, 83, 17, 85, 67], ⟨259, true, (13351/100000)⟩⟩, ⟨.polynomial 87, [90, 84, 16, 86, 68], ⟨359, true, (60017/500000)⟩⟩, ⟨.polynomial 88, [52, 24, 50, 105, 13, 58, 79], ⟨678, true, (174011/1000000)⟩⟩, ⟨.polynomial 89, [91, 36, 41, 39, 9, 37, 27], ⟨168, true, (55119/500000)⟩⟩, ⟨.polynomial 90, [100, 103, 86, 56, 3, 37, 79], ⟨279, true, (17867/125000)⟩⟩, ⟨.polynomial 91, [28, 43, 91, 110, 27, 21, 80], ⟨346, true, (60629/250000)⟩⟩, ⟨.polynomial 30, [34, 93, 102, 110, 33, 4, 77], ⟨57, true, (173561/1000000)⟩⟩, ⟨.polynomial 92, [10, 21, 109, 96, 110, 22, 85], ⟨146, true, (170811/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (170811/1000000)⟩, ⟨57, true, (173561/1000000)⟩, ⟨346, true, (60629/250000)⟩, ⟨279, true, (17867/125000)⟩, ⟨168, true, (55119/500000)⟩, ⟨678, true, (174011/1000000)⟩, ⟨359, true, (60017/500000)⟩, ⟨259, true, (13351/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨146, true, (170811/1000000)⟩, ⟨57, true, (173561/1000000)⟩, ⟨346, true, (60629/250000)⟩, ⟨279, true, (17867/125000)⟩, ⟨168, true, (55119/500000)⟩, ⟨678, true, (174011/1000000)⟩, ⟨359, true, (60017/500000)⟩, ⟨259, true, (13351/100000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨358, true, (98519/1000000)⟩, ⟨137, true, (221413/1000000)⟩, ⟨589, true, (108871/1000000)⟩, ⟨138, true, (53307/500000)⟩, ⟨389, true, (102273/1000000)⟩, ⟨38, true, (9831/100000)⟩, ⟨69, true, (173181/1000000)⟩, ⟨56, true, (163001/1000000)⟩, ⟨149, true, (354879/1000000)⟩, ⟨145, true, (87253/250000)⟩, ⟨369, true, (12293/31250)⟩, ⟨139, true, (18833/40000)⟩, ⟨129, true, (16983/50000)⟩, ⟨239, true, (470003/1000000)⟩, ⟨123, true, (39899/125000)⟩, ⟨58, true, (139873/200000)⟩, ⟨48, true, (381887/1000000)⟩, ⟨45, true, (440977/1000000)⟩, ⟨37, false, (26379/50000)⟩, ⟨37, true, (46191/125000)⟩, ⟨34, true, (395841/1000000)⟩, ⟨378, true, (95971/1000000)⟩, ⟨78, true, (185627/500000)⟩, ⟨67, true, (102339/1000000)⟩, ⟨17, true, (132851/1000000)⟩, ⟨457, true, (26689/200000)⟩, ⟨27, false, (461/1000)⟩, ⟨679, true, (126187/1000000)⟩, ⟨179, true, (33727/200000)⟩, ⟨79, true, (7/32)⟩, ⟨578, true, (20889/125000)⟩, ⟨567, true, (261/2500)⟩, ⟨167, true, (118233/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 38, 41, 42, 44, 48, 49, 50, 51, 52, 56, 58, 59, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 93, [75, 13, 72, 62, 25, 19, 52], ⟨468, true, (26759/125000)⟩⟩, ⟨.polynomial 94, [1, 61, 42, 63, 58, 20, 46], ⟨467, true, (112783/1000000)⟩⟩, ⟨.polynomial 33, [62, 72, 5, 66, 24, 59, 45], ⟨237, true, (141569/500000)⟩⟩, ⟨.polynomial 34, [72, 20, 58, 73, 10, 60, 47], ⟨279, true, (79551/500000)⟩⟩, ⟨.polynomial 35, [59, 68, 64, 22, 10, 61, 47], ⟨357, true, (31757/200000)⟩⟩, ⟨.polynomial 36, [41, 69, 65, 5, 24, 62, 48], ⟨367, true, (101397/500000)⟩⟩, ⟨.polynomial 38, [29, 61, 26, 75, 27, 1, 53], ⟨157, true, (84599/500000)⟩⟩, ⟨.polynomial 39, [66, 40, 31, 64, 32, 0, 58], ⟨178, true, (51453/250000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (51453/250000)⟩, ⟨157, true, (84599/500000)⟩, ⟨367, true, (101397/500000)⟩, ⟨357, true, (31757/200000)⟩, ⟨279, true, (79551/500000)⟩, ⟨237, true, (141569/500000)⟩, ⟨467, true, (112783/1000000)⟩, ⟨468, true, (26759/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [84, 45, 2, 81, 40, 28, 35], ⟨169, true, (39201/250000)⟩⟩, ⟨.polynomial 96, [38, 64, 74, 47, 35, 69, 62], ⟨479, true, (59807/500000)⟩⟩, ⟨.polynomial 43, [19, 48, 34, 70, 24, 65, 63], ⟨789, true, (13653/125000)⟩⟩, ⟨.polynomial 45, [87, 86, 13], ⟨34, true, (107129/250000)⟩⟩, ⟨.polynomial 97, [65, 88, 28], ⟨356, false, (310247/500000)⟩⟩, ⟨.polynomial 46, [41, 14, 8], ⟨35, true, (350937/500000)⟩⟩, ⟨.polynomial 47, [41, 46, 8], ⟨36, false, (222447/1000000)⟩⟩, ⟨.polynomial 47, [91, 47, 9], ⟨37, true, (398133/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (398133/1000000)⟩, ⟨36, false, (222447/1000000)⟩, ⟨35, true, (350937/500000)⟩, ⟨356, false, (310247/500000)⟩, ⟨34, true, (107129/250000)⟩, ⟨789, true, (13653/125000)⟩, ⟨479, true, (59807/500000)⟩, ⟨169, true, (39201/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 98, [0, 54, 76], ⟨39, true, (709883/1000000)⟩⟩, ⟨.polynomial 98, [1, 69, 55], ⟨379, false, (222447/1000000)⟩⟩, ⟨.polynomial 49, [93, 90, 17], ⟨48, true, (50009/125000)⟩⟩, ⟨.polynomial 50, [20, 50, 58], ⟨58, true, (711927/1000000)⟩⟩, ⟨.polynomial 50, [21, 70, 51], ⟨578, false, (2073/6250)⟩⟩, ⟨.polynomial 51, [95, 93, 25], ⟨18, true, (148119/500000)⟩⟩, ⟨.polynomial 99, [53, 60, 11], ⟨89, true, (174807/250000)⟩⟩, ⟨.polynomial 100, [20, 19, 83], ⟨239, true, (13381/25000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (13381/25000)⟩, ⟨89, true, (174807/250000)⟩, ⟨18, true, (148119/500000)⟩, ⟨578, false, (2073/6250)⟩, ⟨58, true, (711927/1000000)⟩, ⟨48, true, (50009/125000)⟩, ⟨379, false, (222447/1000000)⟩, ⟨39, true, (709883/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [92, 90, 15], ⟨129, true, (85701/250000)⟩⟩, ⟨.polynomial 101, [20, 35, 18], ⟨135, true, (137349/250000)⟩⟩, ⟨.polynomial 57, [21, 20, 66], ⟨356, true, (465979/1000000)⟩⟩, ⟨.polynomial 58, [37, 87, 64], ⟨139, true, (60381/125000)⟩⟩, ⟨.polynomial 59, [22, 88, 64], ⟨369, true, (421981/1000000)⟩⟩, ⟨.polynomial 102, [63, 86, 22], ⟨145, true, (395643/1000000)⟩⟩, ⟨.polynomial 103, [64, 28, 70], ⟨456, true, (87657/250000)⟩⟩, ⟨.polynomial 61, [23, 68, 20], ⟨189, true, (483671/1000000)⟩⟩]
def state20 : List Endpoint := [⟨189, true, (483671/1000000)⟩, ⟨456, true, (87657/250000)⟩, ⟨145, true, (395643/1000000)⟩, ⟨369, true, (421981/1000000)⟩, ⟨139, true, (60381/125000)⟩, ⟨356, true, (465979/1000000)⟩, ⟨135, true, (137349/250000)⟩, ⟨129, true, (85701/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [37, 68, 21], ⟨689, true, (204711/500000)⟩⟩, ⟨.polynomial 104, [2, 20], ⟨345, true, (34489/250000)⟩⟩, ⟨.polynomial 105, [4], ⟨134, false, (604357/1000000)⟩⟩, ⟨.polynomial 106, [9], ⟨345, false, (112651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [71, 103, 68, 114, 44, 43, 91], ⟨569, true, (26293/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [91, 103, 52, 115, 38, 106, 92], ⟨567, true, (106507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [91, 11, 54, 114, 19, 101, 97], ⟨468, true, (256251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [92, 34, 40, 23, 53, 89], ⟨78, false, (524681/1000000)⟩⟩]
def state21 : List Endpoint := [⟨78, false, (524681/1000000)⟩, ⟨468, true, (256251/1000000)⟩, ⟨567, true, (106507/1000000)⟩, ⟨569, true, (26293/250000)⟩, ⟨345, false, (112651/250000)⟩, ⟨134, false, (604357/1000000)⟩, ⟨345, true, (34489/250000)⟩, ⟨689, true, (204711/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨78, false, (524681/1000000)⟩, ⟨468, true, (256251/1000000)⟩, ⟨567, true, (106507/1000000)⟩, ⟨569, true, (26293/250000)⟩, ⟨345, false, (112651/250000)⟩, ⟨134, false, (604357/1000000)⟩, ⟨345, true, (34489/250000)⟩, ⟨689, true, (204711/500000)⟩, ⟨189, true, (483671/1000000)⟩, ⟨456, true, (87657/250000)⟩, ⟨369, true, (421981/1000000)⟩, ⟨139, true, (60381/125000)⟩, ⟨129, true, (85701/250000)⟩, ⟨239, true, (13381/25000)⟩, ⟨89, true, (174807/250000)⟩, ⟨18, true, (148119/500000)⟩, ⟨578, false, (2073/6250)⟩, ⟨58, true, (711927/1000000)⟩, ⟨48, true, (50009/125000)⟩, ⟨379, false, (222447/1000000)⟩, ⟨39, true, (709883/1000000)⟩, ⟨37, true, (398133/1000000)⟩, ⟨36, false, (222447/1000000)⟩, ⟨35, true, (350937/500000)⟩, ⟨34, true, (107129/250000)⟩, ⟨789, true, (13653/125000)⟩, ⟨479, true, (59807/500000)⟩, ⟨157, true, (84599/500000)⟩, ⟨367, true, (101397/500000)⟩, ⟨357, true, (31757/200000)⟩, ⟨237, true, (141569/500000)⟩, ⟨57, true, (173561/1000000)⟩, ⟨346, true, (60629/250000)⟩, ⟨168, true, (55119/500000)⟩, ⟨678, true, (174011/1000000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨358, true, (98519/1000000)⟩, ⟨589, true, (108871/1000000)⟩, ⟨138, true, (53307/500000)⟩, ⟨389, true, (102273/1000000)⟩, ⟨38, true, (9831/100000)⟩, ⟨37, false, (26379/50000)⟩, ⟨378, true, (95971/1000000)⟩, ⟨78, true, (185627/500000)⟩, ⟨67, true, (102339/1000000)⟩, ⟨79, true, (7/32)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 34, 35, 37, 41, 42, 44, 45, 48, 49, 51, 52, 53, 54, 67, 70, 71, 72, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [57, 29, 31, 21, 57], ⟨357, false, (304801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [42, 29, 45, 78, 41, 1], ⟨68, false, (40431/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [43, 30, 46, 79, 22, 47], ⟨69, true, (88131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [59, 67, 48, 24, 20, 39, 40], ⟨578, true, (42849/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 0, 47, 35, 78, 64, 12], ⟨179, true, (170359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 39, 78, 49, 36, 22], ⟨56, true, (1357/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 40, 79, 50, 63, 5, 42], ⟨356, false, (116997/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [7, 41, 80, 51, 48, 49], ⟨367, false, (312443/1000000)⟩⟩]
def state22 : List Endpoint := [⟨367, false, (312443/1000000)⟩, ⟨356, false, (116997/200000)⟩, ⟨56, true, (1357/8000)⟩, ⟨179, true, (170359/1000000)⟩, ⟨578, true, (42849/250000)⟩, ⟨69, true, (88131/500000)⟩, ⟨68, false, (40431/200000)⟩, ⟨357, false, (304801/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [8, 42, 81, 52, 64, 27, 47], ⟨369, false, (68291/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [9, 43, 82, 53, 63, 25], ⟨568, false, (304483/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [10, 44, 83, 54, 84, 5, 18], ⟨169, true, (2858/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [64, 18, 8, 84, 51, 31], ⟨36, true, (95091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 19, 9, 85, 92, 84, 25], ⟨236, true, (139923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [65, 42, 84, 43, 25, 24, 73], ⟨179, true, (3877/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [66, 43, 85, 44, 83, 24, 17], ⟨679, true, (4319/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [65, 4, 84, 85, 87, 53, 54], ⟨368, true, (19347/200000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (19347/200000)⟩, ⟨679, true, (4319/31250)⟩, ⟨179, true, (3877/20000)⟩, ⟨236, true, (139923/1000000)⟩, ⟨36, true, (95091/1000000)⟩, ⟨169, true, (2858/15625)⟩, ⟨568, false, (304483/500000)⟩, ⟨369, false, (68291/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 18, 44, 45, 39, 10], ⟨57, true, (17383/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [10, 19, 45, 46, 37, 52, 14], ⟨79, true, (14783/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [9, 3, 82, 46, 40, 74], ⟨37, false, (521989/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [10, 4, 83, 47, 97, 94, 93], ⟨17, true, (140053/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [11, 5, 84, 48, 60, 18, 73], ⟨78, false, (515101/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [12, 6, 85, 49, 86, 70], ⟨137, false, (382159/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [13, 7, 86, 50, 28, 31, 84], ⟨457, true, (37057/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [71, 50, 84, 0, 27, 28], ⟨347, false, (397179/1000000)⟩⟩]
def state24 : List Endpoint := [⟨347, false, (397179/1000000)⟩, ⟨457, true, (37057/250000)⟩, ⟨137, false, (382159/1000000)⟩, ⟨78, false, (515101/1000000)⟩, ⟨17, true, (140053/1000000)⟩, ⟨37, false, (521989/1000000)⟩, ⟨79, true, (14783/62500)⟩, ⟨57, true, (17383/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨347, false, (397179/1000000)⟩, ⟨457, true, (37057/250000)⟩, ⟨137, false, (382159/1000000)⟩, ⟨78, false, (515101/1000000)⟩, ⟨17, true, (140053/1000000)⟩, ⟨37, false, (521989/1000000)⟩, ⟨79, true, (14783/62500)⟩, ⟨57, true, (17383/100000)⟩, ⟨368, true, (19347/200000)⟩, ⟨679, true, (4319/31250)⟩, ⟨179, true, (3877/20000)⟩, ⟨236, true, (139923/1000000)⟩, ⟨36, true, (95091/1000000)⟩, ⟨568, false, (304483/500000)⟩, ⟨369, false, (68291/125000)⟩, ⟨367, false, (312443/1000000)⟩, ⟨578, true, (42849/250000)⟩, ⟨69, true, (88131/500000)⟩, ⟨468, true, (256251/1000000)⟩, ⟨567, true, (106507/1000000)⟩, ⟨569, true, (26293/250000)⟩, ⟨134, false, (604357/1000000)⟩, ⟨345, true, (34489/250000)⟩, ⟨689, true, (204711/500000)⟩, ⟨369, true, (421981/1000000)⟩, ⟨139, true, (60381/125000)⟩, ⟨89, true, (174807/250000)⟩, ⟨18, true, (148119/500000)⟩, ⟨48, true, (50009/125000)⟩, ⟨39, true, (709883/1000000)⟩, ⟨34, true, (107129/250000)⟩, ⟨789, true, (13653/125000)⟩, ⟨479, true, (59807/500000)⟩, ⟨157, true, (84599/500000)⟩, ⟨357, true, (31757/200000)⟩, ⟨346, true, (60629/250000)⟩, ⟨168, true, (55119/500000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨138, true, (53307/500000)⟩, ⟨389, true, (102273/1000000)⟩, ⟨38, true, (9831/100000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21, 25, 26, 27, 29, 30, 31, 34, 35, 38, 39, 42, 44, 48, 49, 50, 51, 53, 56, 57, 59, 62, 63, 64, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 10, 32, 53, 30, 69, 29], ⟨37, true, (40907/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 11, 33, 54, 69, 68, 18], ⟨67, true, (21517/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 12, 34, 55, 30, 29, 28], ⟨78, true, (202371/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [45, 13, 35, 56, 63, 28], ⟨137, true, (30541/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [46, 14, 36, 57, 39, 61, 28], ⟨367, true, (10261/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [47, 15, 37, 58, 64, 43, 44], ⟨378, true, (97691/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [48, 16, 38, 59, 24, 42, 29], ⟨678, true, (215959/1000000)⟩⟩, ⟨.polynomial 107, [12, 7], ⟨34, false, (94259/125000)⟩⟩]
def state25 : List Endpoint := [⟨34, false, (94259/125000)⟩, ⟨678, true, (215959/1000000)⟩, ⟨378, true, (97691/1000000)⟩, ⟨367, true, (10261/50000)⟩, ⟨137, true, (30541/125000)⟩, ⟨78, true, (202371/500000)⟩, ⟨67, true, (21517/200000)⟩, ⟨37, true, (40907/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 108, [7, 15, 42], ⟨35, true, (148337/200000)⟩⟩, ⟨.polynomial 109, [21, 76, 66], ⟨13, true, (281091/1000000)⟩⟩, ⟨.polynomial 69, [9, 16, 66], ⟨39, true, (369299/500000)⟩⟩, ⟨.polynomial 69, [59, 17, 67], ⟨37, false, (254901/500000)⟩⟩, ⟨.polynomial 69, [60, 11, 68], ⟨79, false, (16863/50000)⟩⟩, ⟨.polynomial 72, [20, 10, 29], ⟨58, true, (46873/62500)⟩⟩, ⟨.polynomial 110, [12, 79, 7], ⟨78, true, (13017/31250)⟩⟩, ⟨.polynomial 110, [18, 13, 80], ⟨678, false, (78629/250000)⟩⟩]
def state26 : List Endpoint := [⟨678, false, (78629/250000)⟩, ⟨78, true, (13017/31250)⟩, ⟨58, true, (46873/62500)⟩, ⟨79, false, (16863/50000)⟩, ⟨37, false, (254901/500000)⟩, ⟨39, true, (369299/500000)⟩, ⟨13, true, (281091/1000000)⟩, ⟨35, true, (148337/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 111, [1, 22, 47], ⟨89, true, (95287/125000)⟩⟩, ⟨.polynomial 73, [28, 79, 74], ⟨123, true, (325923/1000000)⟩⟩, ⟨.polynomial 112, [52, 14, 51], ⟨135, true, (572311/1000000)⟩⟩, ⟨.polynomial 77, [53, 14, 38], ⟨356, true, (29407/62500)⟩⟩, ⟨.polynomial 78, [16, 76, 30], ⟨139, true, (265589/500000)⟩⟩, ⟨.polynomial 79, [16, 77, 30], ⟨369, true, (109107/250000)⟩⟩, ⟨.polynomial 80, [23, 75, 55], ⟨145, true, (205213/500000)⟩⟩, ⟨.polynomial 81, [42, 39, 16], ⟨568, true, (246931/500000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (246931/500000)⟩, ⟨145, true, (205213/500000)⟩, ⟨369, true, (109107/250000)⟩, ⟨139, true, (265589/500000)⟩, ⟨356, true, (29407/62500)⟩, ⟨135, true, (572311/1000000)⟩, ⟨123, true, (325923/1000000)⟩, ⟨89, true, (95287/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 82, [15, 22, 36, 31, 12], ⟨56, true, (188943/1000000)⟩⟩, ⟨.polynomial 113, [16, 90, 65, 0, 71], ⟨36, true, (6243/62500)⟩⟩, ⟨.polynomial 83, [0, 32, 15, 24, 14], ⟨69, true, (50553/250000)⟩⟩, ⟨.polynomial 114, [67, 0, 16, 92, 72], ⟨36, true, (101049/1000000)⟩⟩, ⟨.polynomial 84, [99, 67, 17, 92, 71], ⟨38, true, (51927/500000)⟩⟩, ⟨.polynomial 115, [20, 88, 0, 51, 21], ⟨358, true, (13809/125000)⟩⟩, ⟨.polynomial 116, [12, 0, 94, 11, 74], ⟨138, true, (118501/1000000)⟩⟩, ⟨.polynomial 117, [53, 0, 90, 12, 52], ⟨358, true, (57559/500000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (57559/500000)⟩, ⟨138, true, (118501/1000000)⟩, ⟨358, true, (13809/125000)⟩, ⟨38, true, (51927/500000)⟩, ⟨36, true, (101049/1000000)⟩, ⟨69, true, (50553/250000)⟩, ⟨36, true, (6243/62500)⟩, ⟨56, true, (188943/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨358, true, (57559/500000)⟩, ⟨38, true, (51927/500000)⟩, ⟨36, true, (101049/1000000)⟩, ⟨69, true, (50553/250000)⟩, ⟨568, true, (246931/500000)⟩, ⟨145, true, (205213/500000)⟩, ⟨369, true, (109107/250000)⟩, ⟨139, true, (265589/500000)⟩, ⟨356, true, (29407/62500)⟩, ⟨89, true, (95287/125000)⟩, ⟨678, false, (78629/250000)⟩, ⟨78, true, (13017/31250)⟩, ⟨58, true, (46873/62500)⟩, ⟨79, false, (16863/50000)⟩, ⟨37, false, (254901/500000)⟩, ⟨39, true, (369299/500000)⟩, ⟨13, true, (281091/1000000)⟩, ⟨678, true, (215959/1000000)⟩, ⟨378, true, (97691/1000000)⟩, ⟨67, true, (21517/200000)⟩, ⟨137, false, (382159/1000000)⟩, ⟨17, true, (140053/1000000)⟩, ⟨79, true, (14783/62500)⟩, ⟨368, true, (19347/200000)⟩, ⟨679, true, (4319/31250)⟩, ⟨568, false, (304483/500000)⟩, ⟨369, false, (68291/125000)⟩, ⟨367, false, (312443/1000000)⟩, ⟨578, true, (42849/250000)⟩, ⟨567, true, (106507/1000000)⟩, ⟨569, true, (26293/250000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 3, 4, 5, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 30, 34, 36, 38, 40, 41, 45, 46, 47, 48, 51, 52, 69, 73, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 95, 97, 98, 99, 100, 102] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 11, [12, 42, 31, 43, 35], ⟨589, true, (115741/1000000)⟩⟩, ⟨.polynomial 118, [17, 42, 22, 47, 21], ⟨14, true, (57177/250000)⟩⟩, ⟨.polynomial 119, [4, 31, 21, 10, 29], ⟨56, true, (196459/1000000)⟩⟩, ⟨.polynomial 120, [0, 26, 52, 11, 28], ⟨36, true, (103063/1000000)⟩⟩, ⟨.polynomial 121, [23, 8, 53, 33, 14], ⟨56, true, (100213/500000)⟩⟩, ⟨.polynomial 122, [16, 49, 27, 23, 19], ⟨789, true, (3791/31250)⟩⟩, ⟨.polynomial 123, [25, 34, 17, 35, 16], ⟨57, true, (99843/500000)⟩⟩, ⟨.polynomial 124, [0, 1, 18, 46, 20], ⟨578, true, (186689/1000000)⟩⟩]
def state29 : List Endpoint := [⟨578, true, (186689/1000000)⟩, ⟨57, true, (99843/500000)⟩, ⟨789, true, (3791/31250)⟩, ⟨56, true, (100213/500000)⟩, ⟨36, true, (103063/1000000)⟩, ⟨56, true, (196459/1000000)⟩, ⟨14, true, (57177/250000)⟩, ⟨589, true, (115741/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 125, [58, 7, 17, 48, 40], ⟨59, true, (14793/125000)⟩⟩, ⟨.polynomial 87, [54, 49, 16, 51, 42], ⟨359, true, (65303/500000)⟩⟩, ⟨.polynomial 92, [8, 16, 61, 55, 62, 17, 46], ⟨146, true, (3149/15625)⟩⟩, ⟨.polynomial 126, [6, 55, 40, 26, 30, 1, 37], ⟨57, true, (203827/1000000)⟩⟩, ⟨.polynomial 35, [51, 58, 56, 17, 2, 53, 45], ⟨357, true, (34279/200000)⟩⟩, ⟨.polynomial 36, [37, 59, 57, 2, 19, 54, 46], ⟨367, true, (112811/500000)⟩⟩, ⟨.polynomial 127, [25, 44, 8, 9, 23, 43, 39], ⟨79, true, (24519/100000)⟩⟩, ⟨.polynomial 47, [11, 34, 1], ⟨37, true, (43627/100000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (43627/100000)⟩, ⟨79, true, (24519/100000)⟩, ⟨367, true, (112811/500000)⟩, ⟨357, true, (34279/200000)⟩, ⟨57, true, (203827/1000000)⟩, ⟨146, true, (3149/15625)⟩, ⟨359, true, (65303/500000)⟩, ⟨59, true, (14793/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (43627/100000)⟩, ⟨79, true, (24519/100000)⟩, ⟨357, true, (34279/200000)⟩, ⟨57, true, (203827/1000000)⟩, ⟨59, true, (14793/125000)⟩, ⟨578, true, (186689/1000000)⟩, ⟨589, true, (115741/1000000)⟩, ⟨358, true, (57559/500000)⟩, ⟨38, true, (51927/500000)⟩, ⟨69, true, (50553/250000)⟩, ⟨78, true, (13017/31250)⟩, ⟨678, true, (215959/1000000)⟩, ⟨67, true, (21517/200000)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 7, 8, 15, 16, 17, 19, 27, 33, 35, 50, 52, 53, 54, 55, 60, 63, 64, 65, 69] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [3, 10, 5], ⟨58, true, (40353/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [17, 20, 10, 23, 4, 21, 18], ⟨567, true, (111581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [17, 4, 5, 2, 10, 15], ⟨78, false, (477121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [17, 21, 4, 3, 18, 7], ⟨57, false, (65569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [18, 22, 5, 4, 3, 11, 10], ⟨578, true, (19211/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [2, 16, 26, 17, 1, 0], ⟨567, false, (21739/200000)⟩⟩]
def state31 : List Endpoint := [⟨567, false, (21739/200000)⟩, ⟨578, true, (19211/100000)⟩, ⟨57, false, (65569/250000)⟩, ⟨78, false, (477121/1000000)⟩, ⟨567, true, (111581/1000000)⟩, ⟨58, true, (40353/50000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 4) (u := 0) (low := (111581/1000000)) (high := (21739/200000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmpm
