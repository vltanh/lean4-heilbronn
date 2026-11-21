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

/-! The scalar contradiction of the AB/EF route BoundsRmpmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmpmpmppp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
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
  exact ht20

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5214749611101/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5214749611101/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 62, 72, 66, 16], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [70, 59, 69, 62, 15], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [67, 58, 66, 64, 14], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [76, 39, 72, 56, 10], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 4, [58, 44, 57, 45, 12], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 5, [57, 31, 56, 33, 6], ⟨247, true, (124489/1000000)⟩⟩, ⟨.polynomial 6, [78, 43, 75, 54, 13], ⟨57, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [76, 30, 5, 42, 9], ⟨59, true, (53977/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (53977/500000)⟩, ⟨57, true, (120173/1000000)⟩, ⟨247, true, (124489/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨28, true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 31, 66, 47, 19], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 9, [60, 43, 55, 50, 15], ⟨146, true, (64219/500000)⟩⟩, ⟨.polynomial 10, [6, 37, 72, 50, 22], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 11, [45, 73, 44, 9, 6, 8, 27], ⟨168, true, (24729/250000)⟩⟩, ⟨.polynomial 12, [54, 68, 41, 8, 50, 75, 22], ⟨346, true, (66427/500000)⟩⟩, ⟨.polynomial 13, [77, 8, 69, 54, 76, 47, 28], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 14, [63, 5, 58, 53, 61, 48, 20], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 15, [70, 41, 52, 66, 63, 56, 16], ⟨237, true, (98399/500000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (98399/500000)⟩, ⟨569, true, (14397/125000)⟩, ⟨468, true, (14397/125000)⟩, ⟨346, true, (66427/500000)⟩, ⟨168, true, (24729/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (64219/500000)⟩, ⟨139, true, (100951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 42, 38, 57, 53, 6, 17], ⟨367, true, (69831/500000)⟩⟩, ⟨.polynomial 17, [56, 81, 15, 4, 85, 46, 33], ⟨146, true, (75781/500000)⟩⟩, ⟨.polynomial 18, [16, 43, 77, 46, 80, 44, 18], ⟨47, true, (3041/25000)⟩⟩, ⟨.polynomial 19, [58, 76, 17, 2, 87, 41, 35], ⟨167, true, (93193/1000000)⟩⟩, ⟨.polynomial 20, [90, 17, 69], ⟨25, true, (306173/1000000)⟩⟩, ⟨.polynomial 21, [88, 85, 8], ⟨34, true, (159427/500000)⟩⟩, ⟨.polynomial 22, [38, 15, 59], ⟨37, false, (331661/500000)⟩⟩, ⟨.polynomial 23, [90, 80, 6], ⟨37, true, (162831/500000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (162831/500000)⟩, ⟨37, false, (331661/500000)⟩, ⟨34, true, (159427/500000)⟩, ⟨25, true, (306173/1000000)⟩, ⟨167, true, (93193/1000000)⟩, ⟨47, true, (3041/25000)⟩, ⟨146, true, (75781/500000)⟩, ⟨367, true, (69831/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 17, 52], ⟨45, true, (334813/1000000)⟩⟩, ⟨.polynomial 25, [89, 81, 11], ⟨48, true, (37647/125000)⟩⟩, ⟨.polynomial 26, [86, 82, 14], ⟨18, true, (71229/250000)⟩⟩, ⟨.polynomial 27, [11, 75, 64], ⟨235, true, (191399/500000)⟩⟩, ⟨.polynomial 28, [22, 76, 56], ⟨245, true, (310489/1000000)⟩⟩, ⟨.polynomial 29, [78, 73, 14], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 30, [76, 75, 10], ⟨127, true, (279193/1000000)⟩⟩, ⟨.polynomial 31, [68, 14, 53], ⟨356, true, (162831/500000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (162831/500000)⟩, ⟨127, true, (279193/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨245, true, (310489/1000000)⟩, ⟨235, true, (191399/500000)⟩, ⟨18, true, (71229/250000)⟩, ⟨48, true, (37647/125000)⟩, ⟨45, true, (334813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [100, 9], ⟨17, true, (49047/500000)⟩⟩, ⟨.polynomial 33, [5, 37], ⟨234, true, (24921/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [53, 84, 98, 104, 1, 3, 60], ⟨167, true, (59391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [53, 84, 32, 105, 13, 1, 77], ⟨346, true, (75013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [53, 0, 100, 103, 34, 75, 66], ⟨156, true, (81721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 5, 34, 104, 11, 77, 64], ⟨468, true, (170347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [54, 75, 31, 14, 12, 78, 65], ⟨478, true, (7193/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 76, 32, 15, 97, 30, 62], ⟨179, true, (9409/100000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (9409/100000)⟩, ⟨478, true, (7193/62500)⟩, ⟨468, true, (170347/1000000)⟩, ⟨156, true, (81721/500000)⟩, ⟨346, true, (75013/500000)⟩, ⟨167, true, (59391/500000)⟩, ⟨234, true, (24921/200000)⟩, ⟨17, true, (49047/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (9409/100000)⟩, ⟨478, true, (7193/62500)⟩, ⟨468, true, (170347/1000000)⟩, ⟨156, true, (81721/500000)⟩, ⟨167, true, (59391/500000)⟩, ⟨234, true, (24921/200000)⟩, ⟨356, true, (162831/500000)⟩, ⟨259, true, (37647/125000)⟩, ⟨245, true, (310489/1000000)⟩, ⟨235, true, (191399/500000)⟩, ⟨18, true, (71229/250000)⟩, ⟨48, true, (37647/125000)⟩, ⟨45, true, (334813/1000000)⟩, ⟨34, true, (159427/500000)⟩, ⟨25, true, (306173/1000000)⟩, ⟨47, true, (3041/25000)⟩, ⟨146, true, (75781/500000)⟩, ⟨237, true, (98399/500000)⟩, ⟨168, true, (24729/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨15, true, (107811/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 24, 28, 29, 32, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 93, 96, 98, 100, 102, 104, 107, 108, 109, 110, 111, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [36, 2, 68, 72, 12, 71], ⟨56, true, (63533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [37, 3, 69, 73, 35, 50], ⟨568, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 46, 70, 1, 80, 11, 69], ⟨236, true, (30937/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [36, 21, 71, 73, 18, 51, 4], ⟨467, true, (9949/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [35, 59, 68, 21, 82, 44], ⟨37, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [36, 60, 69, 22, 19, 80], ⟨57, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [37, 61, 70, 23, 30, 28, 40], ⟨78, false, (635231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [38, 62, 71, 24, 37, 35], ⟨127, false, (709117/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (709117/1000000)⟩, ⟨78, false, (635231/1000000)⟩, ⟨57, true, (123529/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨467, true, (9949/100000)⟩, ⟨236, true, (30937/250000)⟩, ⟨568, false, (1297/2000)⟩, ⟨56, true, (63533/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [38, 61, 71, 5, 15, 62, 54], ⟨569, true, (148543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [39, 62, 72, 6, 69, 60, 9], ⟨679, true, (119413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [39, 62, 71, 7, 87, 84, 79], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [39, 14, 74, 76, 16, 70, 69], ⟨346, true, (158747/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [40, 15, 75, 77, 79, 31, 33], ⟨368, true, (94413/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 60, 61, 63, 26, 88, 87], ⟨37, true, (354191/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 61, 62, 64, 86, 13, 3], ⟨67, true, (25607/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [41, 62, 63, 65, 26, 86, 25], ⟨78, true, (355229/1000000)⟩⟩]
def state6 : List Endpoint := [⟨78, true, (355229/1000000)⟩, ⟨67, true, (25607/250000)⟩, ⟨37, true, (354191/1000000)⟩, ⟨368, true, (94413/1000000)⟩, ⟨346, true, (158747/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨679, true, (119413/1000000)⟩, ⟨569, true, (148543/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [42, 63, 64, 66, 24, 82], ⟨247, true, (64847/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 64, 65, 67, 5, 23, 70], ⟨367, true, (142329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [44, 65, 66, 68, 75, 37, 39], ⟨378, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 66, 67, 69, 21, 63, 37], ⟨678, true, (140493/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [18, 0, 63, 65, 43, 9, 30], ⟨17, true, (134379/1000000)⟩⟩, ⟨.polynomial 34, [97, 20, 86], ⟨25, true, (156533/500000)⟩⟩, ⟨.polynomial 35, [98, 7, 84], ⟨27, true, (72107/250000)⟩⟩, ⟨.polynomial 36, [96, 12, 76], ⟨13, true, (75493/250000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (75493/250000)⟩, ⟨27, true, (72107/250000)⟩, ⟨25, true, (156533/500000)⟩, ⟨17, true, (134379/1000000)⟩, ⟨678, true, (140493/1000000)⟩, ⟨378, true, (47547/500000)⟩, ⟨367, true, (142329/1000000)⟩, ⟨247, true, (64847/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [39, 18, 74], ⟨45, true, (338169/1000000)⟩⟩, ⟨.polynomial 38, [97, 93, 27], ⟨48, true, (356347/1000000)⟩⟩, ⟨.polynomial 39, [15, 94, 44], ⟨18, true, (19243/62500)⟩⟩, ⟨.polynomial 40, [24, 90, 80], ⟨123, true, (77437/250000)⟩⟩, ⟨.polynomial 41, [11, 92, 78], ⟨245, true, (157847/500000)⟩⟩, ⟨.polynomial 42, [94, 92, 32], ⟨125, true, (174721/500000)⟩⟩, ⟨.polynomial 43, [95, 91, 21], ⟨259, true, (334543/1000000)⟩⟩, ⟨.polynomial 44, [94, 93, 35], ⟨127, true, (152391/500000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (152391/500000)⟩, ⟨259, true, (334543/1000000)⟩, ⟨125, true, (174721/500000)⟩, ⟨245, true, (157847/500000)⟩, ⟨123, true, (77437/250000)⟩, ⟨18, true, (19243/62500)⟩, ⟨48, true, (356347/1000000)⟩, ⟨45, true, (338169/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [94, 93, 22], ⟨279, true, (305413/1000000)⟩⟩, ⟨.polynomial 46, [88, 15, 78], ⟨356, true, (328329/1000000)⟩⟩, ⟨.polynomial 47, [84, 30, 79], ⟨456, true, (28549/100000)⟩⟩, ⟨.polynomial 48, [80, 78, 15], ⟨568, true, (326493/1000000)⟩⟩, ⟨.polynomial 0, [114, 107, 14, 58, 76], ⟨28, true, (54177/500000)⟩⟩, ⟨.polynomial 1, [112, 106, 13, 57, 75], ⟨15, true, (14467/125000)⟩⟩, ⟨.polynomial 49, [32, 106, 109, 23, 31], ⟨56, true, (129989/1000000)⟩⟩, ⟨.polynomial 3, [117, 58, 114, 106, 70], ⟨38, true, (97783/1000000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (97783/1000000)⟩, ⟨56, true, (129989/1000000)⟩, ⟨15, true, (14467/125000)⟩, ⟨28, true, (54177/500000)⟩, ⟨568, true, (326493/1000000)⟩, ⟨456, true, (28549/100000)⟩, ⟨356, true, (328329/1000000)⟩, ⟨279, true, (305413/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨38, true, (97783/1000000)⟩, ⟨56, true, (129989/1000000)⟩, ⟨15, true, (14467/125000)⟩, ⟨28, true, (54177/500000)⟩, ⟨568, true, (326493/1000000)⟩, ⟨456, true, (28549/100000)⟩, ⟨356, true, (328329/1000000)⟩, ⟨279, true, (305413/1000000)⟩, ⟨127, true, (152391/500000)⟩, ⟨259, true, (334543/1000000)⟩, ⟨125, true, (174721/500000)⟩, ⟨245, true, (157847/500000)⟩, ⟨123, true, (77437/250000)⟩, ⟨18, true, (19243/62500)⟩, ⟨48, true, (356347/1000000)⟩, ⟨45, true, (338169/1000000)⟩, ⟨13, true, (75493/250000)⟩, ⟨27, true, (72107/250000)⟩, ⟨25, true, (156533/500000)⟩, ⟨17, true, (134379/1000000)⟩, ⟨378, true, (47547/500000)⟩, ⟨78, true, (355229/1000000)⟩, ⟨67, true, (25607/250000)⟩, ⟨37, true, (354191/1000000)⟩, ⟨368, true, (94413/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨78, false, (635231/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨478, true, (7193/62500)⟩, ⟨156, true, (81721/500000)⟩, ⟨235, true, (191399/500000)⟩, ⟨146, true, (75781/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 29, 32, 33, 35, 38, 41, 43, 49, 56, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [12, 64, 73, 65, 41], ⟨138, true, (26321/250000)⟩⟩, ⟨.polynomial 6, [19, 63, 80, 71, 41], ⟨57, true, (6219/50000)⟩⟩, ⟨.polynomial 7, [81, 56, 4, 63, 38], ⟨59, true, (27619/250000)⟩⟩, ⟨.polynomial 50, [13, 65, 73, 66, 43], ⟨157, true, (97183/1000000)⟩⟩, ⟨.polynomial 8, [20, 58, 79, 67, 48], ⟨139, true, (26047/250000)⟩⟩, ⟨.polynomial 10, [5, 61, 81, 69, 50], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 51, [17, 80, 11, 9, 77, 20, 49], ⟨246, true, (106599/1000000)⟩⟩, ⟨.polynomial 52, [79, 69, 62, 39, 15, 73, 43], ⟨247, true, (133863/1000000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (133863/1000000)⟩, ⟨246, true, (106599/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨139, true, (26047/250000)⟩, ⟨157, true, (97183/1000000)⟩, ⟨59, true, (27619/250000)⟩, ⟨57, true, (6219/50000)⟩, ⟨138, true, (26321/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [23, 32, 64, 86, 22, 14, 51], ⟨346, true, (179779/1000000)⟩⟩, ⟨.polynomial 15, [41, 64, 71, 81, 79, 74, 44], ⟨237, true, (53489/250000)⟩⟩, ⟨.polynomial 16, [16, 65, 63, 75, 72, 43, 45], ⟨367, true, (151639/1000000)⟩⟩, ⟨.polynomial 17, [74, 88, 13, 2, 27, 16, 60], ⟨146, true, (42127/250000)⟩⟩, ⟨.polynomial 18, [14, 42, 25, 69, 88, 67, 46], ⟨47, true, (128877/1000000)⟩⟩, ⟨.polynomial 54, [7, 38, 89, 73, 13, 44, 62], ⟨168, true, (104809/1000000)⟩⟩, ⟨.polynomial 55, [70, 33, 90, 69, 28, 10, 60], ⟨178, true, (2023/12500)⟩⟩, ⟨.polynomial 20, [95, 16, 86], ⟨25, true, (315989/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (315989/1000000)⟩, ⟨178, true, (2023/12500)⟩, ⟨168, true, (104809/1000000)⟩, ⟨47, true, (128877/1000000)⟩, ⟨146, true, (42127/250000)⟩, ⟨367, true, (151639/1000000)⟩, ⟨237, true, (53489/250000)⟩, ⟨346, true, (179779/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [94, 93, 7], ⟨34, true, (365779/1000000)⟩⟩, ⟨.polynomial 26, [42, 91, 3], ⟨18, true, (313781/1000000)⟩⟩, ⟨.polynomial 27, [8, 88, 80], ⟨235, true, (99989/250000)⟩⟩, ⟨.polynomial 28, [11, 89, 76], ⟨245, true, (319863/1000000)⟩⟩, ⟨.polynomial 31, [82, 9, 73], ⟨356, true, (337639/1000000)⟩⟩, ⟨.polynomial 56, [78, 76, 17], ⟨145, true, (283183/1000000)⟩⟩, ⟨.polynomial 57, [39, 49], ⟨28, true, (6833/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [74, 16, 100, 103, 42, 31, 78], ⟨167, true, (127937/1000000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (127937/1000000)⟩, ⟨28, true, (6833/62500)⟩, ⟨145, true, (283183/1000000)⟩, ⟨356, true, (337639/1000000)⟩, ⟨245, true, (319863/1000000)⟩, ⟨235, true, (99989/250000)⟩, ⟨18, true, (313781/1000000)⟩, ⟨34, true, (365779/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [74, 15, 101, 102, 26, 87, 2], ⟨156, true, (170071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 4, 26, 103, 39, 89, 81], ⟨468, true, (38889/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 88, 24, 49, 40, 90, 82], ⟨478, true, (60471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 89, 25, 50, 102, 22, 81], ⟨179, true, (94587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 88, 53, 106, 49, 48, 13], ⟨678, true, (28231/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [57, 18, 51, 107, 104, 24, 1], ⟨169, true, (47497/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [75, 4, 104, 107, 79, 96, 24], ⟨356, false, (126531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 35, 105, 32, 113, 12, 104], ⟨236, true, (125569/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (125569/1000000)⟩, ⟨356, false, (126531/200000)⟩, ⟨169, true, (47497/500000)⟩, ⟨678, true, (28231/200000)⟩, ⟨179, true, (94587/1000000)⟩, ⟨478, true, (60471/500000)⟩, ⟨468, true, (38889/200000)⟩, ⟨156, true, (170071/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 84, 53, 30, 114, 13, 105], ⟨237, true, (54351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [75, 19, 107, 58, 20, 88, 6], ⟨467, true, (102297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [61, 5, 108, 56, 32, 110], ⟨56, true, (130113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [75, 97, 105, 2, 19, 114], ⟨57, true, (124741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [76, 98, 106, 3, 13, 36, 79], ⟨78, false, (634407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [76, 97, 106, 5, 46, 98, 91], ⟨569, true, (30649/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 98, 107, 6, 45, 96, 10], ⟨679, true, (123233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [77, 98, 106, 7, 120, 55, 114], ⟨16, true, (118809/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (118809/1000000)⟩, ⟨679, true, (123233/1000000)⟩, ⟨569, true, (30649/200000)⟩, ⟨78, false, (634407/1000000)⟩, ⟨57, true, (124741/1000000)⟩, ⟨56, true, (130113/1000000)⟩, ⟨467, true, (102297/1000000)⟩, ⟨237, true, (54351/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨16, true, (118809/1000000)⟩, ⟨679, true, (123233/1000000)⟩, ⟨569, true, (30649/200000)⟩, ⟨78, false, (634407/1000000)⟩, ⟨57, true, (124741/1000000)⟩, ⟨56, true, (130113/1000000)⟩, ⟨467, true, (102297/1000000)⟩, ⟨237, true, (54351/250000)⟩, ⟨236, true, (125569/1000000)⟩, ⟨356, false, (126531/200000)⟩, ⟨169, true, (47497/500000)⟩, ⟨478, true, (60471/500000)⟩, ⟨468, true, (38889/200000)⟩, ⟨156, true, (170071/1000000)⟩, ⟨167, true, (127937/1000000)⟩, ⟨28, true, (6833/62500)⟩, ⟨356, true, (337639/1000000)⟩, ⟨245, true, (319863/1000000)⟩, ⟨18, true, (313781/1000000)⟩, ⟨34, true, (365779/1000000)⟩, ⟨168, true, (104809/1000000)⟩, ⟨47, true, (128877/1000000)⟩, ⟨146, true, (42127/250000)⟩, ⟨367, true, (151639/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨139, true, (26047/250000)⟩, ⟨157, true, (97183/1000000)⟩, ⟨59, true, (27619/250000)⟩, ⟨138, true, (26321/250000)⟩, ⟨15, true, (14467/125000)⟩, ⟨568, true, (326493/1000000)⟩, ⟨48, true, (356347/1000000)⟩, ⟨13, true, (75493/250000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 22, 23, 26, 27, 28, 29, 34, 35, 36, 37, 39, 42, 44, 54, 56, 66, 68, 69, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [39, 13, 67, 69, 71, 24, 28], ⟨368, true, (18981/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [10, 53, 24, 61, 26, 54, 11], ⟨179, true, (94937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 28, 56, 58, 21, 79, 34], ⟨37, true, (1889/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 29, 57, 59, 78, 8, 3], ⟨67, true, (103401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [41, 30, 58, 60, 35, 78, 22], ⟨78, true, (383987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [42, 31, 59, 61, 67, 29, 33], ⟨378, true, (47911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [43, 32, 60, 62, 18, 36, 26], ⟨678, true, (156939/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [42, 0, 58, 59, 36, 7, 25], ⟨17, true, (144577/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (144577/1000000)⟩, ⟨678, true, (156939/1000000)⟩, ⟨378, true, (47911/500000)⟩, ⟨78, true, (383987/1000000)⟩, ⟨67, true, (103401/1000000)⟩, ⟨37, true, (1889/5000)⟩, ⟨179, true, (94937/1000000)⟩, ⟨368, true, (18981/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [86, 13, 77], ⟨25, true, (316113/1000000)⟩⟩, ⟨.polynomial 35, [87, 5, 75], ⟨27, true, (289401/1000000)⟩⟩, ⟨.polynomial 36, [86, 10, 68], ⟨13, true, (304809/1000000)⟩⟩, ⟨.polynomial 37, [32, 15, 67], ⟨45, true, (173309/500000)⟩⟩, ⟨.polynomial 38, [87, 84, 24], ⟨48, true, (76089/200000)⟩⟩, ⟨.polynomial 39, [13, 85, 33], ⟨18, true, (158309/500000)⟩⟩, ⟨.polynomial 58, [21, 82, 74], ⟨235, true, (100851/250000)⟩⟩, ⟨.polynomial 40, [23, 82, 73], ⟨123, true, (311569/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (311569/1000000)⟩, ⟨235, true, (100851/250000)⟩, ⟨18, true, (158309/500000)⟩, ⟨48, true, (76089/200000)⟩, ⟨45, true, (173309/500000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨27, true, (289401/1000000)⟩, ⟨25, true, (316113/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [85, 83, 29], ⟨125, true, (356071/1000000)⟩⟩, ⟨.polynomial 43, [86, 82, 19], ⟨259, true, (67849/200000)⟩⟩, ⟨.polynomial 44, [85, 84, 32], ⟨127, true, (313937/1000000)⟩⟩, ⟨.polynomial 45, [85, 84, 20], ⟨279, true, (309233/1000000)⟩⟩, ⟨.polynomial 47, [76, 26, 72], ⟨456, true, (288297/1000000)⟩⟩, ⟨.polynomial 48, [73, 72, 14], ⟨568, true, (342939/1000000)⟩⟩, ⟨.polynomial 1, [99, 95, 11, 49, 69], ⟨15, true, (117017/1000000)⟩⟩, ⟨.polynomial 49, [27, 95, 97, 19, 26], ⟨56, true, (657/5000)⟩⟩]
def state17 : List Endpoint := [⟨56, true, (657/5000)⟩, ⟨15, true, (117017/1000000)⟩, ⟨568, true, (342939/1000000)⟩, ⟨456, true, (288297/1000000)⟩, ⟨279, true, (309233/1000000)⟩, ⟨127, true, (313937/1000000)⟩, ⟨259, true, (67849/200000)⟩, ⟨125, true, (356071/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [104, 48, 101, 95, 66], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 4, [9, 87, 96, 88, 68], ⟨138, true, (5277/50000)⟩⟩, ⟨.polynomial 6, [17, 86, 103, 94, 68], ⟨57, true, (31189/250000)⟩⟩, ⟨.polynomial 7, [104, 80, 4, 86, 65], ⟨59, true, (27721/250000)⟩⟩, ⟨.polynomial 50, [11, 88, 96, 89, 70], ⟨157, true, (49001/500000)⟩⟩, ⟨.polynomial 8, [18, 82, 102, 90, 74], ⟨139, true, (26147/250000)⟩⟩, ⟨.polynomial 10, [5, 85, 104, 92, 76], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 51, [48, 103, 10, 46, 100, 18, 75], ⟨246, true, (55133/500000)⟩⟩]
def state18 : List Endpoint := [⟨246, true, (55133/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨139, true, (26147/250000)⟩, ⟨157, true, (49001/500000)⟩, ⟨59, true, (27721/250000)⟩, ⟨57, true, (31189/250000)⟩, ⟨138, true, (5277/50000)⟩, ⟨38, true, (1528/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [90, 14, 42, 17, 2, 101, 71], ⟨369, true, (95499/1000000)⟩⟩, ⟨.polynomial 52, [103, 93, 87, 18, 14, 97, 71], ⟨247, true, (6867/50000)⟩⟩, ⟨.polynomial 53, [22, 33, 89, 110, 21, 50, 78], ⟨346, true, (6061/31250)⟩⟩, ⟨.polynomial 16, [51, 89, 87, 98, 95, 57, 72], ⟨367, true, (155979/1000000)⟩⟩, ⟨.polynomial 17, [97, 111, 13, 1, 25, 15, 85], ⟨146, true, (172563/1000000)⟩⟩, ⟨.polynomial 60, [114, 48, 6, 58, 12, 93, 81], ⟨347, true, (24103/200000)⟩⟩, ⟨.polynomial 18, [15, 49, 24, 94, 112, 92, 74], ⟨47, true, (130867/1000000)⟩⟩, ⟨.polynomial 54, [8, 39, 113, 97, 14, 52, 88], ⟨168, true, (105867/1000000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (105867/1000000)⟩, ⟨47, true, (130867/1000000)⟩, ⟨347, true, (24103/200000)⟩, ⟨146, true, (172563/1000000)⟩, ⟨367, true, (155979/1000000)⟩, ⟨346, true, (6061/31250)⟩, ⟨247, true, (6867/50000)⟩, ⟨369, true, (95499/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨168, true, (105867/1000000)⟩, ⟨47, true, (130867/1000000)⟩, ⟨347, true, (24103/200000)⟩, ⟨146, true, (172563/1000000)⟩, ⟨367, true, (155979/1000000)⟩, ⟨346, true, (6061/31250)⟩, ⟨247, true, (6867/50000)⟩, ⟨369, true, (95499/1000000)⟩, ⟨246, true, (55133/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨139, true, (26147/250000)⟩, ⟨157, true, (49001/500000)⟩, ⟨59, true, (27721/250000)⟩, ⟨57, true, (31189/250000)⟩, ⟨138, true, (5277/50000)⟩, ⟨38, true, (1528/15625)⟩, ⟨56, true, (657/5000)⟩, ⟨15, true, (117017/1000000)⟩, ⟨568, true, (342939/1000000)⟩, ⟨279, true, (309233/1000000)⟩, ⟨127, true, (313937/1000000)⟩, ⟨259, true, (67849/200000)⟩, ⟨125, true, (356071/1000000)⟩, ⟨235, true, (100851/250000)⟩, ⟨48, true, (76089/200000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨27, true, (289401/1000000)⟩, ⟨17, true, (144577/1000000)⟩, ⟨678, true, (156939/1000000)⟩, ⟨378, true, (47911/500000)⟩, ⟨78, true, (383987/1000000)⟩, ⟨67, true, (103401/1000000)⟩, ⟨37, true, (1889/5000)⟩, ⟨179, true, (94937/1000000)⟩, ⟨16, true, (118809/1000000)⟩, ⟨78, false, (634407/1000000)⟩, ⟨356, false, (126531/200000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 43, 49, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [81, 16, 72], ⟨25, true, (1587/5000)⟩⟩, ⟨.polynomial 21, [80, 79, 6], ⟨34, true, (23747/62500)⟩⟩, ⟨.polynomial 26, [36, 77, 2], ⟨18, true, (79419/250000)⟩⟩, ⟨.polynomial 28, [9, 74, 62], ⟨245, true, (16167/50000)⟩⟩, ⟨.polynomial 31, [67, 8, 59], ⟨356, true, (341979/1000000)⟩⟩, ⟨.polynomial 56, [64, 62, 16], ⟨145, true, (142001/500000)⟩⟩, ⟨.polynomial 57, [32, 41], ⟨28, true, (10993/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [60, 15, 85, 88, 24, 29, 1], ⟨156, true, (171743/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (171743/1000000)⟩, ⟨28, true, (10993/100000)⟩, ⟨145, true, (142001/500000)⟩, ⟨356, true, (341979/1000000)⟩, ⟨245, true, (16167/50000)⟩, ⟨18, true, (79419/250000)⟩, ⟨34, true, (23747/62500)⟩, ⟨25, true, (1587/5000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [61, 16, 86, 89, 35, 28, 65], ⟨167, true, (6551/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 4, 25, 88, 33, 74, 67], ⟨468, true, (205151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 73, 23, 42, 34, 75, 68], ⟨478, true, (123499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [62, 72, 45, 90, 12, 13, 68], ⟨467, true, (103289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [50, 16, 43, 91, 88, 22, 45], ⟨169, true, (761/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 31, 88, 29, 96, 36, 87], ⟨236, true, (25187/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 68, 44, 27, 97, 37, 88], ⟨237, true, (114493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [50, 43, 90, 46, 28, 92], ⟨56, true, (65701/500000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (65701/500000)⟩, ⟨237, true, (114493/500000)⟩, ⟨236, true, (25187/200000)⟩, ⟨169, true, (761/8000)⟩, ⟨467, true, (103289/1000000)⟩, ⟨478, true, (123499/1000000)⟩, ⟨468, true, (205151/1000000)⟩, ⟨167, true, (6551/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [62, 79, 87, 1, 15, 96], ⟨57, true, (24983/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [63, 80, 88, 2, 10, 32, 65], ⟨78, false, (634331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [63, 79, 88, 4, 39, 80, 74], ⟨569, true, (38477/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 80, 89, 5, 38, 79, 52], ⟨679, true, (123839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 27, 88, 6, 102, 45, 96], ⟨16, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [58, 12, 90, 91, 95, 35, 50], ⟨368, true, (47507/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [58, 77, 26, 85, 32, 78, 9], ⟨179, true, (19003/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 34, 80, 82, 21, 103, 48], ⟨37, true, (76447/200000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (76447/200000)⟩, ⟨179, true, (19003/200000)⟩, ⟨368, true, (47507/500000)⟩, ⟨16, true, (2979/25000)⟩, ⟨679, true, (123839/1000000)⟩, ⟨569, true, (38477/250000)⟩, ⟨78, false, (634331/1000000)⟩, ⟨57, true, (24983/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 35, 81, 83, 102, 8, 3], ⟨67, true, (12959/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 36, 82, 84, 49, 102, 22], ⟨78, true, (19541/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [67, 37, 83, 85, 91, 35, 40], ⟨378, true, (19173/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [68, 38, 84, 86, 17, 45, 27], ⟨678, true, (10147/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [67, 0, 82, 83, 45, 7, 25], ⟨17, true, (1461/10000)⟩⟩, ⟨.polynomial 34, [110, 13, 101], ⟨25, true, (158701/500000)⟩⟩, ⟨.polynomial 35, [111, 5, 99], ⟨27, true, (36209/125000)⟩⟩, ⟨.polynomial 36, [110, 10, 92], ⟨13, true, (7629/25000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (7629/25000)⟩, ⟨27, true, (36209/125000)⟩, ⟨25, true, (158701/500000)⟩, ⟨17, true, (1461/10000)⟩, ⟨678, true, (10147/62500)⟩, ⟨378, true, (19173/200000)⟩, ⟨78, true, (19541/50000)⟩, ⟨67, true, (12959/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨13, true, (7629/25000)⟩, ⟨27, true, (36209/125000)⟩, ⟨25, true, (158701/500000)⟩, ⟨17, true, (1461/10000)⟩, ⟨678, true, (10147/62500)⟩, ⟨378, true, (19173/200000)⟩, ⟨78, true, (19541/50000)⟩, ⟨67, true, (12959/125000)⟩, ⟨37, true, (76447/200000)⟩, ⟨179, true, (19003/200000)⟩, ⟨368, true, (47507/500000)⟩, ⟨16, true, (2979/25000)⟩, ⟨679, true, (123839/1000000)⟩, ⟨569, true, (38477/250000)⟩, ⟨78, false, (634331/1000000)⟩, ⟨57, true, (24983/200000)⟩, ⟨237, true, (114493/500000)⟩, ⟨236, true, (25187/200000)⟩, ⟨169, true, (761/8000)⟩, ⟨467, true, (103289/1000000)⟩, ⟨478, true, (123499/1000000)⟩, ⟨468, true, (205151/1000000)⟩, ⟨167, true, (6551/50000)⟩, ⟨156, true, (171743/1000000)⟩, ⟨28, true, (10993/100000)⟩, ⟨356, true, (341979/1000000)⟩, ⟨245, true, (16167/50000)⟩, ⟨168, true, (105867/1000000)⟩, ⟨47, true, (130867/1000000)⟩, ⟨146, true, (172563/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨59, true, (27721/250000)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 33, 35, 41, 44, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [28, 15, 56], ⟨45, true, (174391/500000)⟩⟩, ⟨.polynomial 38, [76, 73, 22], ⟨48, true, (391151/1000000)⟩⟩, ⟨.polynomial 39, [13, 74, 29], ⟨18, true, (318027/1000000)⟩⟩, ⟨.polynomial 58, [19, 71, 63], ⟨235, true, (207493/500000)⟩⟩, ⟨.polynomial 40, [21, 71, 62], ⟨123, true, (62387/200000)⟩⟩, ⟨.polynomial 42, [74, 72, 28], ⟨125, true, (357743/1000000)⟩⟩, ⟨.polynomial 43, [75, 71, 19], ⟨259, true, (84977/250000)⟩⟩, ⟨.polynomial 44, [74, 73, 29], ⟨127, true, (15851/50000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (15851/50000)⟩, ⟨259, true, (84977/250000)⟩, ⟨125, true, (357743/1000000)⟩, ⟨123, true, (62387/200000)⟩, ⟨235, true, (207493/500000)⟩, ⟨18, true, (318027/1000000)⟩, ⟨48, true, (391151/1000000)⟩, ⟨45, true, (174391/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [74, 73, 20], ⟨279, true, (309839/1000000)⟩⟩, ⟨.polynomial 47, [65, 28, 61], ⟨456, true, (289289/1000000)⟩⟩, ⟨.polynomial 48, [62, 61, 14], ⟨568, true, (5443/15625)⟩⟩, ⟨.polynomial 1, [88, 84, 11, 42, 58], ⟨15, true, (117211/1000000)⟩⟩, ⟨.polynomial 49, [27, 84, 86, 19, 26], ⟨56, true, (131737/1000000)⟩⟩, ⟨.polynomial 4, [8, 75, 84, 76, 57], ⟨138, true, (13199/125000)⟩⟩, ⟨.polynomial 6, [16, 74, 91, 82, 57], ⟨57, true, (31229/250000)⟩⟩, ⟨.polynomial 7, [92, 68, 3, 74, 54], ⟨59, true, (55473/500000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (55473/500000)⟩, ⟨57, true, (31229/250000)⟩, ⟨138, true, (13199/125000)⟩, ⟨56, true, (131737/1000000)⟩, ⟨15, true, (117211/1000000)⟩, ⟨568, true, (5443/15625)⟩, ⟨456, true, (289289/1000000)⟩, ⟨279, true, (309839/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 50, [10, 76, 84, 77, 59], ⟨157, true, (3069/31250)⟩⟩, ⟨.polynomial 8, [17, 70, 90, 78, 63], ⟨139, true, (104637/1000000)⟩⟩, ⟨.polynomial 51, [44, 90, 8, 42, 87, 16, 63], ⟨246, true, (112093/1000000)⟩⟩, ⟨.polynomial 59, [77, 12, 37, 15, 1, 88, 59], ⟨369, true, (96963/1000000)⟩⟩, ⟨.polynomial 52, [90, 80, 74, 16, 12, 84, 59], ⟨247, true, (139003/1000000)⟩⟩, ⟨.polynomial 53, [20, 31, 76, 97, 19, 46, 66], ⟨346, true, (20029/100000)⟩⟩, ⟨.polynomial 16, [47, 76, 74, 85, 82, 51, 60], ⟨367, true, (157367/1000000)⟩⟩, ⟨.polynomial 17, [84, 98, 11, 1, 23, 13, 72], ⟨146, true, (86957/500000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (86957/500000)⟩, ⟨367, true, (157367/1000000)⟩, ⟨346, true, (20029/100000)⟩, ⟨247, true, (139003/1000000)⟩, ⟨369, true, (96963/1000000)⟩, ⟨246, true, (112093/1000000)⟩, ⟨139, true, (104637/1000000)⟩, ⟨157, true, (3069/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [101, 44, 54, 52, 56, 80, 69], ⟨347, true, (61381/500000)⟩⟩, ⟨.polynomial 18, [13, 45, 22, 81, 99, 79, 62], ⟨47, true, (131417/1000000)⟩⟩, ⟨.polynomial 54, [56, 37, 100, 84, 58, 49, 75], ⟨168, true, (106093/1000000)⟩⟩, ⟨.polynomial 20, [105, 14, 96], ⟨25, true, (317737/1000000)⟩⟩, ⟨.polynomial 21, [104, 103, 6], ⟨34, true, (38629/100000)⟩⟩, ⟨.polynomial 26, [40, 101, 2], ⟨18, true, (318253/1000000)⟩⟩, ⟨.polynomial 28, [9, 98, 86], ⟨245, true, (325003/1000000)⟩⟩, ⟨.polynomial 31, [91, 8, 83], ⟨356, true, (343367/1000000)⟩⟩]
def state27 : List Endpoint := [⟨356, true, (343367/1000000)⟩, ⟨245, true, (325003/1000000)⟩, ⟨18, true, (318253/1000000)⟩, ⟨34, true, (38629/100000)⟩, ⟨25, true, (317737/1000000)⟩, ⟨168, true, (106093/1000000)⟩, ⟨47, true, (131417/1000000)⟩, ⟨347, true, (61381/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [88, 86, 15], ⟨145, true, (17763/62500)⟩⟩, ⟨.polynomial 57, [34, 47], ⟨28, true, (22011/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [84, 15, 109, 112, 22, 28, 1], ⟨156, true, (86069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [85, 16, 110, 113, 38, 27, 89], ⟨167, true, (6591/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 4, 23, 112, 34, 98, 91], ⟨468, true, (1049/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [86, 97, 22, 45, 35, 99, 92], ⟨478, true, (24927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [86, 96, 49, 114, 12, 13, 92], ⟨467, true, (51893/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [74, 16, 46, 115, 112, 21, 48], ⟨169, true, (95149/1000000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (95149/1000000)⟩, ⟨467, true, (51893/500000)⟩, ⟨478, true, (24927/200000)⟩, ⟨468, true, (1049/5000)⟩, ⟨167, true, (6591/50000)⟩, ⟨156, true, (86069/500000)⟩, ⟨28, true, (22011/200000)⟩, ⟨145, true, (17763/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨169, true, (95149/1000000)⟩, ⟨467, true, (51893/500000)⟩, ⟨478, true, (24927/200000)⟩, ⟨468, true, (1049/5000)⟩, ⟨167, true, (6591/50000)⟩, ⟨156, true, (86069/500000)⟩, ⟨28, true, (22011/200000)⟩, ⟨356, true, (343367/1000000)⟩, ⟨245, true, (325003/1000000)⟩, ⟨18, true, (318253/1000000)⟩, ⟨34, true, (38629/100000)⟩, ⟨25, true, (317737/1000000)⟩, ⟨168, true, (106093/1000000)⟩, ⟨47, true, (131417/1000000)⟩, ⟨146, true, (86957/500000)⟩, ⟨367, true, (157367/1000000)⟩, ⟨369, true, (96963/1000000)⟩, ⟨139, true, (104637/1000000)⟩, ⟨157, true, (3069/31250)⟩, ⟨59, true, (55473/500000)⟩, ⟨57, true, (31229/250000)⟩, ⟨138, true, (13199/125000)⟩, ⟨56, true, (131737/1000000)⟩, ⟨15, true, (117211/1000000)⟩, ⟨568, true, (5443/15625)⟩, ⟨279, true, (309839/1000000)⟩, ⟨259, true, (84977/250000)⟩, ⟨235, true, (207493/500000)⟩, ⟨48, true, (391151/1000000)⟩, ⟨13, true, (7629/25000)⟩, ⟨678, true, (10147/62500)⟩, ⟨378, true, (19173/200000)⟩, ⟨78, true, (19541/50000)⟩, ⟨67, true, (12959/125000)⟩, ⟨179, true, (19003/200000)⟩, ⟨78, false, (634331/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 36, 38, 40, 44, 45, 46, 47, 49, 54, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 24, 77, 22, 85, 27, 76], ⟨236, true, (31791/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 57, 33, 21, 86, 28, 77], ⟨237, true, (23657/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [37, 32, 79, 35, 22, 81], ⟨56, true, (65869/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [51, 68, 76, 1, 14, 85], ⟨57, true, (124957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [52, 69, 77, 2, 10, 41, 54], ⟨78, false, (158579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 68, 77, 4, 31, 69, 63], ⟨569, true, (154001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 69, 78, 5, 31, 68, 40], ⟨679, true, (123943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 23, 77, 6, 91, 36, 85], ⟨16, true, (119203/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (119203/1000000)⟩, ⟨679, true, (123943/1000000)⟩, ⟨569, true, (154001/1000000)⟩, ⟨78, false, (158579/250000)⟩, ⟨57, true, (124957/1000000)⟩, ⟨56, true, (65869/500000)⟩, ⟨237, true, (23657/100000)⟩, ⟨236, true, (31791/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [47, 12, 79, 80, 84, 29, 39], ⟨368, true, (95027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [47, 66, 24, 74, 26, 67, 9], ⟨179, true, (47513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 28, 69, 71, 20, 92, 39], ⟨37, true, (383601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 29, 70, 72, 91, 8, 3], ⟨67, true, (20747/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 30, 71, 73, 40, 91, 21], ⟨78, true, (98273/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [56, 31, 72, 74, 80, 49, 34], ⟨378, true, (95873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [57, 32, 73, 75, 17, 38, 26], ⟨678, true, (41061/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [56, 0, 71, 72, 38, 7, 24], ⟨17, true, (146327/1000000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (146327/1000000)⟩, ⟨678, true, (41061/250000)⟩, ⟨378, true, (95873/1000000)⟩, ⟨78, true, (98273/250000)⟩, ⟨67, true, (20747/200000)⟩, ⟨37, true, (383601/1000000)⟩, ⟨179, true, (47513/500000)⟩, ⟨368, true, (95027/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [99, 4, 87], ⟨27, true, (57947/200000)⟩⟩, ⟨.polynomial 36, [98, 9, 80], ⟨13, true, (305203/1000000)⟩⟩, ⟨.polynomial 37, [31, 14, 79], ⟨45, true, (174687/500000)⟩⟩, ⟨.polynomial 38, [99, 96, 22], ⟨48, true, (1979/5000)⟩⟩, ⟨.polynomial 39, [12, 97, 32], ⟨18, true, (39787/125000)⟩⟩, ⟨.polynomial 58, [19, 94, 86], ⟨235, true, (42257/100000)⟩⟩, ⟨.polynomial 40, [21, 94, 85], ⟨123, true, (78291/250000)⟩⟩, ⟨.polynomial 42, [97, 95, 28], ⟨125, true, (179069/500000)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (179069/500000)⟩, ⟨123, true, (78291/250000)⟩, ⟨235, true, (42257/100000)⟩, ⟨18, true, (39787/125000)⟩, ⟨48, true, (1979/5000)⟩, ⟨45, true, (174687/500000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨27, true, (57947/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [98, 94, 18], ⟨259, true, (340001/1000000)⟩⟩, ⟨.polynomial 44, [97, 96, 29], ⟨127, true, (15891/50000)⟩⟩, ⟨.polynomial 45, [97, 96, 19], ⟨279, true, (309943/1000000)⟩⟩, ⟨.polynomial 47, [88, 28, 84], ⟨456, true, (144893/500000)⟩⟩, ⟨.polynomial 48, [85, 84, 13], ⟨568, true, (87561/250000)⟩⟩, ⟨.polynomial 1, [111, 107, 11, 48, 81], ⟨15, true, (2931/25000)⟩⟩, ⟨.polynomial 49, [26, 107, 109, 18, 25], ⟨56, true, (16477/125000)⟩⟩, ⟨.polynomial 4, [8, 98, 107, 99, 80], ⟨138, true, (21153/200000)⟩⟩]
def state32 : List Endpoint := [⟨138, true, (21153/200000)⟩, ⟨56, true, (16477/125000)⟩, ⟨15, true, (2931/25000)⟩, ⟨568, true, (87561/250000)⟩, ⟨456, true, (144893/500000)⟩, ⟨279, true, (309943/1000000)⟩, ⟨127, true, (15891/50000)⟩, ⟨259, true, (340001/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨138, true, (21153/200000)⟩, ⟨56, true, (16477/125000)⟩, ⟨15, true, (2931/25000)⟩, ⟨568, true, (87561/250000)⟩, ⟨456, true, (144893/500000)⟩, ⟨279, true, (309943/1000000)⟩, ⟨127, true, (15891/50000)⟩, ⟨259, true, (340001/1000000)⟩, ⟨125, true, (179069/500000)⟩, ⟨235, true, (42257/100000)⟩, ⟨18, true, (39787/125000)⟩, ⟨48, true, (1979/5000)⟩, ⟨45, true, (174687/500000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨27, true, (57947/200000)⟩, ⟨17, true, (146327/1000000)⟩, ⟨378, true, (95873/1000000)⟩, ⟨78, true, (98273/250000)⟩, ⟨67, true, (20747/200000)⟩, ⟨37, true, (383601/1000000)⟩, ⟨179, true, (47513/500000)⟩, ⟨368, true, (95027/1000000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨78, false, (158579/250000)⟩, ⟨57, true, (124957/1000000)⟩, ⟨169, true, (95149/1000000)⟩, ⟨478, true, (24927/200000)⟩, ⟨156, true, (86069/500000)⟩, ⟨28, true, (22011/200000)⟩, ⟨356, true, (343367/1000000)⟩, ⟨245, true, (325003/1000000)⟩, ⟨47, true, (131417/1000000)⟩, ⟨146, true, (86957/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 32, 34, 37, 38, 39, 40, 45, 46, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 7, [79, 55, 2, 61, 41], ⟨59, true, (22191/200000)⟩⟩, ⟨.polynomial 50, [9, 63, 71, 64, 46], ⟨157, true, (98257/1000000)⟩⟩, ⟨.polynomial 8, [15, 57, 77, 65, 50], ⟨139, true, (104643/1000000)⟩⟩, ⟨.polynomial 51, [33, 77, 7, 31, 74, 14, 50], ⟨246, true, (56433/500000)⟩⟩, ⟨.polynomial 59, [64, 11, 29, 13, 1, 75, 46], ⟨369, true, (24463/250000)⟩⟩, ⟨.polynomial 52, [77, 67, 61, 14, 11, 71, 46], ⟨247, true, (139921/1000000)⟩⟩, ⟨.polynomial 53, [18, 27, 63, 84, 17, 35, 53], ⟨346, true, (507/2500)⟩⟩, ⟨.polynomial 16, [36, 63, 61, 72, 69, 39, 47], ⟨367, true, (7891/50000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (7891/50000)⟩, ⟨346, true, (507/2500)⟩, ⟨247, true, (139921/1000000)⟩, ⟨369, true, (24463/250000)⟩, ⟨246, true, (56433/500000)⟩, ⟨139, true, (104643/1000000)⟩, ⟨157, true, (98257/1000000)⟩, ⟨59, true, (22191/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 17, [71, 85, 10, 1, 21, 12, 59], ⟨146, true, (43611/250000)⟩⟩, ⟨.polynomial 60, [88, 35, 42, 40, 43, 67, 56], ⟨347, true, (123723/1000000)⟩⟩, ⟨.polynomial 18, [12, 36, 20, 68, 86, 66, 49], ⟨47, true, (32903/250000)⟩⟩, ⟨.polynomial 54, [44, 33, 87, 71, 45, 38, 62], ⟨168, true, (106141/1000000)⟩⟩, ⟨.polynomial 20, [92, 13, 83], ⟨25, true, (39727/125000)⟩⟩, ⟨.polynomial 21, [91, 90, 6], ⟨34, true, (243/625)⟩⟩, ⟨.polynomial 26, [36, 88, 2], ⟨18, true, (39793/125000)⟩⟩, ⟨.polynomial 28, [9, 85, 73], ⟨245, true, (325921/1000000)⟩⟩]
def state34 : List Endpoint := [⟨245, true, (325921/1000000)⟩, ⟨18, true, (39793/125000)⟩, ⟨34, true, (243/625)⟩, ⟨25, true, (39727/125000)⟩, ⟨168, true, (106141/1000000)⟩, ⟨47, true, (32903/250000)⟩, ⟨347, true, (123723/1000000)⟩, ⟨146, true, (43611/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 31, [78, 8, 70], ⟨356, true, (17191/50000)⟩⟩, ⟨.polynomial 56, [75, 73, 15], ⟨145, true, (284257/1000000)⟩⟩, ⟨.polynomial 57, [32, 41], ⟨28, true, (110083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [71, 15, 96, 99, 21, 27, 1], ⟨156, true, (172219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [72, 16, 97, 100, 35, 26, 76], ⟨167, true, (16503/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 4, 22, 99, 32, 85, 78], ⟨468, true, (105889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 84, 46, 41, 33, 86, 79], ⟨478, true, (15641/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [73, 83, 45, 101, 12, 13, 79], ⟨467, true, (103989/1000000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (103989/1000000)⟩, ⟨478, true, (15641/125000)⟩, ⟨468, true, (105889/500000)⟩, ⟨167, true, (16503/125000)⟩, ⟨156, true, (172219/1000000)⟩, ⟨28, true, (110083/1000000)⟩, ⟨145, true, (284257/1000000)⟩, ⟨356, true, (17191/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [61, 16, 42, 102, 99, 21, 44], ⟨169, true, (5947/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 28, 99, 26, 107, 34, 98], ⟨236, true, (3999/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [73, 79, 43, 50, 108, 35, 99], ⟨237, true, (120403/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [72, 89, 97, 0, 14, 106], ⟨57, true, (124967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [73, 90, 98, 1, 9, 62, 75], ⟨78, false, (79289/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [73, 89, 98, 3, 36, 90, 84], ⟨569, true, (77007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 90, 99, 4, 35, 89, 50], ⟨679, true, (61981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 26, 98, 5, 112, 44, 106], ⟨16, true, (14901/125000)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (14901/125000)⟩, ⟨679, true, (61981/500000)⟩, ⟨569, true, (77007/500000)⟩, ⟨78, false, (79289/125000)⟩, ⟨57, true, (124967/1000000)⟩, ⟨237, true, (120403/500000)⟩, ⟨236, true, (3999/31250)⟩, ⟨169, true, (5947/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨16, true, (14901/125000)⟩, ⟨679, true, (61981/500000)⟩, ⟨569, true, (77007/500000)⟩, ⟨78, false, (79289/125000)⟩, ⟨57, true, (124967/1000000)⟩, ⟨237, true, (120403/500000)⟩, ⟨236, true, (3999/31250)⟩, ⟨169, true, (5947/62500)⟩, ⟨467, true, (103989/1000000)⟩, ⟨478, true, (15641/125000)⟩, ⟨468, true, (105889/500000)⟩, ⟨167, true, (16503/125000)⟩, ⟨156, true, (172219/1000000)⟩, ⟨28, true, (110083/1000000)⟩, ⟨356, true, (17191/50000)⟩, ⟨245, true, (325921/1000000)⟩, ⟨18, true, (39793/125000)⟩, ⟨34, true, (243/625)⟩, ⟨168, true, (106141/1000000)⟩, ⟨47, true, (32903/250000)⟩, ⟨146, true, (43611/250000)⟩, ⟨367, true, (7891/50000)⟩, ⟨139, true, (104643/1000000)⟩, ⟨157, true, (98257/1000000)⟩, ⟨59, true, (22191/200000)⟩, ⟨138, true, (21153/200000)⟩, ⟨56, true, (16477/125000)⟩, ⟨15, true, (2931/25000)⟩, ⟨568, true, (87561/250000)⟩, ⟨48, true, (1979/5000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨378, true, (95873/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 29, 30, 31, 32, 33, 34, 35, 43, 45, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [35, 11, 67, 68, 72, 25, 31], ⟨368, true, (1901/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [35, 54, 22, 62, 23, 55, 8], ⟨179, true, (95027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 25, 57, 59, 19, 80, 32], ⟨37, true, (15363/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 26, 58, 60, 79, 29, 3], ⟨67, true, (103749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 27, 59, 61, 33, 79, 20], ⟨78, true, (393971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [44, 28, 60, 62, 68, 37, 30], ⟨378, true, (47951/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 29, 61, 63, 16, 34, 24], ⟨678, true, (164943/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [44, 0, 59, 60, 34, 7, 23], ⟨17, true, (73181/500000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (73181/500000)⟩, ⟨678, true, (164943/1000000)⟩, ⟨378, true, (47951/500000)⟩, ⟨78, true, (393971/1000000)⟩, ⟨67, true, (103749/1000000)⟩, ⟨37, true, (15363/40000)⟩, ⟨179, true, (95027/1000000)⟩, ⟨368, true, (1901/20000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 35, [87, 4, 75], ⟨27, true, (289749/1000000)⟩⟩, ⟨.polynomial 36, [86, 9, 68], ⟨13, true, (38151/125000)⟩⟩, ⟨.polynomial 37, [29, 14, 67], ⟨45, true, (349579/1000000)⟩⟩, ⟨.polynomial 38, [87, 84, 21], ⟨48, true, (198889/500000)⟩⟩, ⟨.polynomial 39, [12, 85, 30], ⟨18, true, (318349/1000000)⟩⟩, ⟨.polynomial 58, [18, 82, 74], ⟨235, true, (213403/500000)⟩⟩, ⟨.polynomial 40, [20, 82, 73], ⟨123, true, (19623/62500)⟩⟩, ⟨.polynomial 42, [85, 83, 27], ⟨125, true, (358219/1000000)⟩⟩]
def state38 : List Endpoint := [⟨125, true, (358219/1000000)⟩, ⟨123, true, (19623/62500)⟩, ⟨235, true, (213403/500000)⟩, ⟨18, true, (318349/1000000)⟩, ⟨48, true, (198889/500000)⟩, ⟨45, true, (349579/1000000)⟩, ⟨13, true, (38151/125000)⟩, ⟨27, true, (289749/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 43, [86, 82, 18], ⟨259, true, (170007/500000)⟩⟩, ⟨.polynomial 44, [85, 84, 28], ⟨127, true, (39753/125000)⟩⟩, ⟨.polynomial 45, [85, 84, 19], ⟨279, true, (154981/500000)⟩⟩, ⟨.polynomial 47, [76, 27, 72], ⟨456, true, (289989/1000000)⟩⟩, ⟨.polynomial 48, [73, 72, 13], ⟨568, true, (350943/1000000)⟩⟩, ⟨.polynomial 1, [99, 95, 11, 45, 69], ⟨15, true, (117243/1000000)⟩⟩, ⟨.polynomial 49, [26, 95, 97, 18, 25], ⟨56, true, (131833/1000000)⟩⟩, ⟨.polynomial 4, [8, 86, 95, 87, 68], ⟨138, true, (52939/500000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (52939/500000)⟩, ⟨56, true, (131833/1000000)⟩, ⟨15, true, (117243/1000000)⟩, ⟨568, true, (350943/1000000)⟩, ⟨456, true, (289989/1000000)⟩, ⟨279, true, (154981/500000)⟩, ⟨127, true, (39753/125000)⟩, ⟨259, true, (170007/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 7, [102, 78, 2, 84, 64], ⟨59, true, (27739/250000)⟩⟩, ⟨.polynomial 50, [9, 86, 94, 87, 69], ⟨157, true, (98267/1000000)⟩⟩, ⟨.polynomial 8, [16, 80, 100, 88, 73], ⟨139, true, (26161/250000)⟩⟩, ⟨.polynomial 51, [42, 100, 7, 40, 97, 15, 73], ⟨246, true, (14151/125000)⟩⟩, ⟨.polynomial 59, [87, 11, 35, 14, 1, 98, 69], ⟨369, true, (98339/1000000)⟩⟩, ⟨.polynomial 52, [100, 90, 84, 15, 11, 94, 69], ⟨247, true, (140399/1000000)⟩⟩, ⟨.polynomial 53, [19, 29, 86, 107, 18, 44, 76], ⟨346, true, (50953/250000)⟩⟩, ⟨.polynomial 16, [45, 86, 84, 95, 92, 51, 70], ⟨367, true, (78991/500000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (78991/500000)⟩, ⟨346, true, (50953/250000)⟩, ⟨247, true, (140399/1000000)⟩, ⟨369, true, (98339/1000000)⟩, ⟨246, true, (14151/125000)⟩, ⟨139, true, (26161/250000)⟩, ⟨157, true, (98267/1000000)⟩, ⟨59, true, (27739/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨367, true, (78991/500000)⟩, ⟨346, true, (50953/250000)⟩, ⟨247, true, (140399/1000000)⟩, ⟨369, true, (98339/1000000)⟩, ⟨246, true, (14151/125000)⟩, ⟨139, true, (26161/250000)⟩, ⟨157, true, (98267/1000000)⟩, ⟨59, true, (27739/250000)⟩, ⟨138, true, (52939/500000)⟩, ⟨56, true, (131833/1000000)⟩, ⟨15, true, (117243/1000000)⟩, ⟨568, true, (350943/1000000)⟩, ⟨456, true, (289989/1000000)⟩, ⟨279, true, (154981/500000)⟩, ⟨127, true, (39753/125000)⟩, ⟨259, true, (170007/500000)⟩, ⟨125, true, (358219/1000000)⟩, ⟨235, true, (213403/500000)⟩, ⟨18, true, (318349/1000000)⟩, ⟨48, true, (198889/500000)⟩, ⟨13, true, (38151/125000)⟩, ⟨27, true, (289749/1000000)⟩, ⟨17, true, (73181/500000)⟩, ⟨378, true, (47951/500000)⟩, ⟨78, true, (393971/1000000)⟩, ⟨67, true, (103749/1000000)⟩, ⟨37, true, (15363/40000)⟩, ⟨179, true, (95027/1000000)⟩, ⟨16, true, (14901/125000)⟩, ⟨78, false, (79289/125000)⟩, ⟨57, true, (124967/1000000)⟩, ⟨478, true, (15641/125000)⟩, ⟨156, true, (172219/1000000)⟩, ⟨47, true, (32903/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨127, false, (709117/1000000)⟩, ⟨37, false, (1297/2000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 32, 35, 36, 41, 44, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 17, [62, 76, 10, 1, 20, 12, 50], ⟨146, true, (174653/1000000)⟩⟩, ⟨.polynomial 60, [79, 32, 35, 34, 36, 58, 48], ⟨347, true, (24827/200000)⟩⟩, ⟨.polynomial 18, [12, 33, 20, 59, 77, 57, 42], ⟨47, true, (131689/1000000)⟩⟩, ⟨.polynomial 54, [37, 31, 78, 62, 38, 35, 53], ⟨168, true, (106151/1000000)⟩⟩, ⟨.polynomial 20, [83, 13, 74], ⟨25, true, (317833/1000000)⟩⟩, ⟨.polynomial 21, [82, 81, 6], ⟨34, true, (97453/250000)⟩⟩, ⟨.polynomial 26, [34, 79, 2], ⟨18, true, (318359/1000000)⟩⟩, ⟨.polynomial 28, [9, 76, 64], ⟨245, true, (326399/1000000)⟩⟩]
def state41 : List Endpoint := [⟨245, true, (326399/1000000)⟩, ⟨18, true, (318359/1000000)⟩, ⟨34, true, (97453/250000)⟩, ⟨25, true, (317833/1000000)⟩, ⟨168, true, (106151/1000000)⟩, ⟨47, true, (131689/1000000)⟩, ⟨347, true, (24827/200000)⟩, ⟨146, true, (174653/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 31, [69, 8, 61], ⟨356, true, (171991/500000)⟩⟩, ⟨.polynomial 56, [66, 64, 15], ⟨145, true, (284267/1000000)⟩⟩, ⟨.polynomial 57, [31, 39], ⟨28, true, (110089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [62, 15, 87, 90, 21, 27, 1], ⟨156, true, (86117/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [63, 16, 88, 91, 34, 26, 67], ⟨167, true, (33021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 4, 22, 90, 32, 76, 69], ⟨468, true, (21261/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 75, 44, 40, 33, 77, 70], ⟨478, true, (62669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [64, 74, 43, 92, 12, 13, 70], ⟨467, true, (4163/40000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (4163/40000)⟩, ⟨478, true, (62669/500000)⟩, ⟨468, true, (21261/100000)⟩, ⟨167, true, (33021/250000)⟩, ⟨156, true, (86117/500000)⟩, ⟨28, true, (110089/1000000)⟩, ⟨145, true, (284267/1000000)⟩, ⟨356, true, (171991/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [54, 16, 41, 93, 90, 21, 43], ⟨169, true, (95153/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 28, 90, 26, 98, 34, 89], ⟨236, true, (64209/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 70, 42, 48, 99, 35, 90], ⟨237, true, (1519/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [64, 80, 88, 0, 14, 97], ⟨57, true, (124969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 79, 88, 2, 35, 80, 74], ⟨569, true, (4813/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 80, 89, 3, 34, 79, 48], ⟨679, true, (61983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 25, 88, 4, 102, 42, 96], ⟨16, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [60, 10, 90, 91, 95, 31, 46], ⟨368, true, (95069/1000000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (95069/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨679, true, (61983/500000)⟩, ⟨569, true, (4813/31250)⟩, ⟨57, true, (124969/1000000)⟩, ⟨237, true, (1519/6250)⟩, ⟨236, true, (64209/500000)⟩, ⟨169, true, (95153/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [60, 77, 24, 85, 29, 78, 7], ⟨179, true, (23757/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 31, 80, 82, 19, 103, 45], ⟨37, true, (6004/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 32, 81, 83, 102, 35, 3], ⟨67, true, (12969/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 33, 82, 84, 46, 102, 20], ⟨78, true, (49291/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [69, 34, 83, 85, 91, 62, 36], ⟨378, true, (95921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 35, 84, 86, 15, 40, 25], ⟨678, true, (41303/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [69, 0, 82, 83, 40, 7, 23], ⟨17, true, (73183/500000)⟩⟩, ⟨.polynomial 35, [110, 4, 98], ⟨27, true, (36219/125000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (36219/125000)⟩, ⟨17, true, (73183/500000)⟩, ⟨678, true, (41303/250000)⟩, ⟨378, true, (95921/1000000)⟩, ⟨78, true, (49291/125000)⟩, ⟨67, true, (12969/125000)⟩, ⟨37, true, (6004/15625)⟩, ⟨179, true, (23757/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨27, true, (36219/125000)⟩, ⟨17, true, (73183/500000)⟩, ⟨678, true, (41303/250000)⟩, ⟨378, true, (95921/1000000)⟩, ⟨78, true, (49291/125000)⟩, ⟨67, true, (12969/125000)⟩, ⟨37, true, (6004/15625)⟩, ⟨179, true, (23757/250000)⟩, ⟨368, true, (95069/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨679, true, (61983/500000)⟩, ⟨569, true, (4813/31250)⟩, ⟨57, true, (124969/1000000)⟩, ⟨237, true, (1519/6250)⟩, ⟨236, true, (64209/500000)⟩, ⟨467, true, (4163/40000)⟩, ⟨478, true, (62669/500000)⟩, ⟨468, true, (21261/100000)⟩, ⟨167, true, (33021/250000)⟩, ⟨156, true, (86117/500000)⟩, ⟨28, true, (110089/1000000)⟩, ⟨356, true, (171991/500000)⟩, ⟨245, true, (326399/1000000)⟩, ⟨168, true, (106151/1000000)⟩, ⟨47, true, (131689/1000000)⟩, ⟨146, true, (174653/1000000)⟩, ⟨59, true, (27739/250000)⟩, ⟨78, false, (79289/125000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨127, false, (709117/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 31, 39, 61, 66, 67, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [66, 9, 49], ⟨13, true, (305209/1000000)⟩⟩, ⟨.polynomial 37, [25, 13, 48], ⟨45, true, (174829/500000)⟩⟩, ⟨.polynomial 38, [67, 64, 19], ⟨48, true, (39861/100000)⟩⟩, ⟨.polynomial 39, [12, 65, 26], ⟨18, true, (7959/25000)⟩⟩, ⟨.polynomial 58, [17, 62, 54], ⟨235, true, (5363/12500)⟩⟩, ⟨.polynomial 40, [19, 62, 54], ⟨123, true, (157209/500000)⟩⟩, ⟨.polynomial 42, [65, 63, 25], ⟨125, true, (179117/500000)⟩⟩, ⟨.polynomial 43, [66, 62, 18], ⟨259, true, (21251/62500)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (21251/62500)⟩, ⟨125, true, (179117/500000)⟩, ⟨123, true, (157209/500000)⟩, ⟨235, true, (5363/12500)⟩, ⟨18, true, (7959/25000)⟩, ⟨48, true, (39861/100000)⟩, ⟨45, true, (174829/500000)⟩, ⟨13, true, (305209/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [65, 64, 26], ⟨127, true, (79521/250000)⟩⟩, ⟨.polynomial 45, [65, 64, 19], ⟨279, true, (154983/500000)⟩⟩, ⟨.polynomial 47, [57, 25, 53], ⟨456, true, (11603/40000)⟩⟩, ⟨.polynomial 48, [54, 53, 13], ⟨568, true, (87803/250000)⟩⟩, ⟨.polynomial 1, [79, 75, 11, 38, 51], ⟨15, true, (29311/250000)⟩⟩, ⟨.polynomial 49, [25, 75, 77, 18, 40], ⟨56, true, (131837/1000000)⟩⟩, ⟨.polynomial 4, [8, 66, 75, 67, 51], ⟨138, true, (52971/500000)⟩⟩, ⟨.polynomial 50, [8, 65, 73, 66, 51], ⟨157, true, (98269/1000000)⟩⟩]
def state46 : List Endpoint := [⟨157, true, (98269/1000000)⟩, ⟨138, true, (52971/500000)⟩, ⟨56, true, (131837/1000000)⟩, ⟨15, true, (29311/250000)⟩, ⟨568, true, (87803/250000)⟩, ⟨456, true, (11603/40000)⟩, ⟨279, true, (154983/500000)⟩, ⟨127, true, (79521/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [38, 78, 5, 36, 75, 13, 54], ⟨246, true, (1417/12500)⟩⟩, ⟨.polynomial 52, [77, 67, 62, 12, 8, 71, 51], ⟨247, true, (35161/250000)⟩⟩, ⟨.polynomial 53, [16, 26, 64, 84, 15, 39, 56], ⟨346, true, (51057/250000)⟩⟩, ⟨.polynomial 16, [40, 64, 62, 72, 69, 44, 52], ⟨367, true, (39511/250000)⟩⟩, ⟨.polynomial 17, [71, 85, 7, 1, 19, 9, 60], ⟨146, true, (174739/1000000)⟩⟩, ⟨.polynomial 60, [88, 37, 49, 45, 50, 68, 59], ⟨347, true, (12431/100000)⟩⟩, ⟨.polynomial 18, [9, 38, 18, 69, 86, 67, 54], ⟨47, true, (3293/25000)⟩⟩, ⟨.polynomial 54, [51, 32, 87, 72, 52, 42, 63], ⟨168, true, (106153/1000000)⟩⟩]
def state47 : List Endpoint := [⟨168, true, (106153/1000000)⟩, ⟨47, true, (3293/25000)⟩, ⟨347, true, (12431/100000)⟩, ⟨146, true, (174739/1000000)⟩, ⟨367, true, (39511/250000)⟩, ⟨346, true, (51057/250000)⟩, ⟨247, true, (35161/250000)⟩, ⟨246, true, (1417/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 24, [1, 36, 71], ⟨45, true, (349689/1000000)⟩⟩, ⟨.polynomial 26, [34, 87, 1], ⟨18, true, (159181/500000)⟩⟩, ⟨.polynomial 28, [8, 84, 73], ⟨245, true, (81661/250000)⟩⟩, ⟨.polynomial 31, [77, 7, 70], ⟨356, true, (86011/250000)⟩⟩, ⟨.polynomial 56, [75, 73, 12], ⟨145, true, (284269/1000000)⟩⟩, ⟨.polynomial 57, [29, 56], ⟨28, true, (110091/1000000)⟩⟩, ⟨.polynomial 61, [1], ⟨134, false, (715731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [72, 14, 96, 99, 32, 22, 76], ⟨167, true, (16513/125000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (16513/125000)⟩, ⟨134, false, (715731/1000000)⟩, ⟨28, true, (110091/1000000)⟩, ⟨145, true, (284269/1000000)⟩, ⟨356, true, (86011/250000)⟩, ⟨245, true, (81661/250000)⟩, ⟨18, true, (159181/500000)⟩, ⟨45, true, (349689/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨167, true, (16513/125000)⟩, ⟨134, false, (715731/1000000)⟩, ⟨28, true, (110091/1000000)⟩, ⟨356, true, (86011/250000)⟩, ⟨245, true, (81661/250000)⟩, ⟨18, true, (159181/500000)⟩, ⟨45, true, (349689/1000000)⟩, ⟨168, true, (106153/1000000)⟩, ⟨47, true, (3293/25000)⟩, ⟨347, true, (12431/100000)⟩, ⟨146, true, (174739/1000000)⟩, ⟨247, true, (35161/250000)⟩, ⟨157, true, (98269/1000000)⟩, ⟨138, true, (52971/500000)⟩, ⟨56, true, (131837/1000000)⟩, ⟨15, true, (29311/250000)⟩, ⟨568, true, (87803/250000)⟩, ⟨279, true, (154983/500000)⟩, ⟨259, true, (21251/62500)⟩, ⟨235, true, (5363/12500)⟩, ⟨48, true, (39861/100000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨378, true, (95921/1000000)⟩, ⟨78, true, (49291/125000)⟩, ⟨37, true, (6004/15625)⟩, ⟨179, true, (23757/250000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨57, true, (124969/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨127, false, (709117/1000000)⟩, ⟨568, false, (1297/2000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 22, 24, 27, 29, 31, 35, 36, 38, 39, 41, 44, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 3, 14, 64, 20, 50, 44], ⟨468, true, (106479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [39, 49, 28, 25, 21, 51, 45], ⟨478, true, (62713/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [39, 18, 62, 16, 70, 21, 61], ⟨236, true, (25731/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [40, 43, 26, 30, 71, 22, 62], ⟨237, true, (244181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [39, 51, 59, 1, 15, 13, 47], ⟨467, true, (833/8000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 52, 60, 2, 22, 51, 30], ⟨679, true, (1937/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [36, 6, 60, 61, 65, 19, 28], ⟨368, true, (2377/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 19, 50, 52, 27, 69, 12], ⟨78, true, (15779/40000)⟩⟩]
def state49 : List Endpoint := [⟨78, true, (15779/40000)⟩, ⟨368, true, (2377/25000)⟩, ⟨679, true, (1937/15625)⟩, ⟨467, true, (833/8000)⟩, ⟨237, true, (244181/1000000)⟩, ⟨236, true, (25731/200000)⟩, ⟨478, true, (62713/500000)⟩, ⟨468, true, (106479/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [41, 20, 51, 53, 58, 36, 21], ⟨378, true, (95931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [42, 21, 52, 54, 8, 25, 16], ⟨678, true, (165319/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [41, 0, 50, 51, 25, 36, 15], ⟨17, true, (146367/1000000)⟩⟩, ⟨.polynomial 38, [74, 71, 10], ⟨48, true, (199479/500000)⟩⟩, ⟨.polynomial 58, [8, 68, 60], ⟨235, true, (430181/1000000)⟩⟩, ⟨.polynomial 40, [10, 68, 60], ⟨123, true, (62931/200000)⟩⟩, ⟨.polynomial 44, [69, 68, 14], ⟨127, true, (39763/125000)⟩⟩, ⟨.polynomial 45, [69, 68, 9], ⟨279, true, (19373/62500)⟩⟩]
def state50 : List Endpoint := [⟨279, true, (19373/62500)⟩, ⟨127, true, (39763/125000)⟩, ⟨123, true, (62931/200000)⟩, ⟨235, true, (430181/1000000)⟩, ⟨48, true, (199479/500000)⟩, ⟨17, true, (146367/1000000)⟩, ⟨678, true, (165319/1000000)⟩, ⟨378, true, (95931/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [61, 11, 57], ⟨456, true, (2321/8000)⟩⟩, ⟨.polynomial 48, [58, 57, 7], ⟨568, true, (351319/1000000)⟩⟩, ⟨.polynomial 4, [4, 68, 77, 69, 54], ⟨138, true, (4239/40000)⟩⟩, ⟨.polynomial 51, [23, 79, 2, 21, 76, 7, 56], ⟨246, true, (11343/100000)⟩⟩, ⟨.polynomial 52, [78, 68, 63, 7, 5, 72, 54], ⟨247, true, (4399/31250)⟩⟩, ⟨.polynomial 53, [27, 14, 65, 85, 9, 24, 58], ⟨346, true, (204401/1000000)⟩⟩, ⟨.polynomial 16, [25, 65, 63, 73, 70, 32, 55], ⟨367, true, (39517/250000)⟩⟩, ⟨.polynomial 17, [72, 86, 38, 1, 44, 6, 61], ⟨146, true, (174779/1000000)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (174779/1000000)⟩, ⟨367, true, (39517/250000)⟩, ⟨346, true, (204401/1000000)⟩, ⟨247, true, (4399/31250)⟩, ⟨246, true, (11343/100000)⟩, ⟨138, true, (4239/40000)⟩, ⟨568, true, (351319/1000000)⟩, ⟨456, true, (2321/8000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨146, true, (174779/1000000)⟩, ⟨367, true, (39517/250000)⟩, ⟨247, true, (4399/31250)⟩, ⟨246, true, (11343/100000)⟩, ⟨138, true, (4239/40000)⟩, ⟨568, true, (351319/1000000)⟩, ⟨279, true, (19373/62500)⟩, ⟨127, true, (39763/125000)⟩, ⟨235, true, (430181/1000000)⟩, ⟨48, true, (199479/500000)⟩, ⟨17, true, (146367/1000000)⟩, ⟨378, true, (95931/1000000)⟩, ⟨78, true, (15779/40000)⟩, ⟨478, true, (62713/500000)⟩, ⟨134, false, (715731/1000000)⟩, ⟨18, true, (159181/500000)⟩, ⟨168, true, (106153/1000000)⟩, ⟨47, true, (3293/25000)⟩, ⟨157, true, (98269/1000000)⟩, ⟨56, true, (131837/1000000)⟩, ⟨15, true, (29311/250000)⟩, ⟨259, true, (21251/62500)⟩, ⟨13, true, (305209/1000000)⟩, ⟨179, true, (23757/250000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨57, true, (124969/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨127, false, (709117/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16, 22, 25, 29, 31, 32, 36, 38, 39, 42, 45, 49, 50, 51, 52, 53, 54, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [57, 13, 26, 17, 27, 40, 32], ⟨347, true, (124383/1000000)⟩⟩, ⟨.polynomial 18, [21, 14, 16, 41, 55, 39, 30], ⟨47, true, (131733/1000000)⟩⟩, ⟨.polynomial 24, [0, 27, 42], ⟨45, true, (174851/500000)⟩⟩, ⟨.polynomial 31, [46, 4, 39], ⟨356, true, (86017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [38, 7, 59, 62, 14, 11, 42], ⟨167, true, (132113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 1, 24, 61, 14, 50, 44], ⟨468, true, (213103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 11, 58, 25, 66, 14, 57], ⟨236, true, (16097/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [39, 42, 19, 32, 67, 15, 58], ⟨237, true, (244751/1000000)⟩⟩]
def state52 : List Endpoint := [⟨237, true, (244751/1000000)⟩, ⟨236, true, (16097/125000)⟩, ⟨468, true, (213103/1000000)⟩, ⟨167, true, (132113/1000000)⟩, ⟨356, true, (86017/250000)⟩, ⟨45, true, (174851/500000)⟩, ⟨47, true, (131733/1000000)⟩, ⟨347, true, (124383/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [39, 50, 57, 1, 10, 7, 46], ⟨467, true, (104153/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 4, 57, 58, 60, 13, 20], ⟨368, true, (47543/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 28, 48, 50, 19, 64, 25], ⟨78, true, (49317/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [41, 29, 49, 51, 5, 16, 27], ⟨678, true, (82681/500000)⟩⟩, ⟨.polynomial 38, [67, 64, 6], ⟨48, true, (399103/1000000)⟩⟩, ⟨.polynomial 58, [5, 63, 56], ⟨235, true, (430751/1000000)⟩⟩, ⟨.polynomial 47, [54, 5, 50], ⟨456, true, (290153/1000000)⟩⟩, ⟨.polynomial 48, [51, 50, 3], ⟨568, true, (175681/500000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (175681/500000)⟩, ⟨456, true, (290153/1000000)⟩, ⟨235, true, (430751/1000000)⟩, ⟨48, true, (399103/1000000)⟩, ⟨678, true, (82681/500000)⟩, ⟨78, true, (49317/125000)⟩, ⟨368, true, (47543/500000)⟩, ⟨467, true, (104153/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨568, true, (175681/500000)⟩, ⟨456, true, (290153/1000000)⟩, ⟨235, true, (430751/1000000)⟩, ⟨48, true, (399103/1000000)⟩, ⟨78, true, (49317/125000)⟩, ⟨368, true, (47543/500000)⟩, ⟨356, true, (86017/250000)⟩, ⟨45, true, (174851/500000)⟩, ⟨146, true, (174779/1000000)⟩, ⟨279, true, (19373/62500)⟩, ⟨134, false, (715731/1000000)⟩, ⟨56, true, (131837/1000000)⟩, ⟨15, true, (29311/250000)⟩, ⟨259, true, (21251/62500)⟩, ⟨13, true, (305209/1000000)⟩, ⟨179, true, (23757/250000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨57, true, (124969/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 5, 6, 12, 13, 16, 22, 30, 35, 36, 37, 38, 39, 40, 41, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [7, 5, 26, 42, 3, 6, 20], ⟨346, true, (25559/125000)⟩⟩, ⟨.polynomial 16, [7, 26, 24, 33, 30, 9, 19], ⟨367, true, (158079/1000000)⟩⟩, ⟨.polynomial 17, [32, 43, 14, 1, 16, 3, 23], ⟨146, true, (87399/500000)⟩⟩, ⟨.polynomial 31, [32, 1, 26], ⟨356, true, (344079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [25, 0, 15, 46, 7, 35, 30], ⟨468, true, (53291/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [25, 5, 43, 16, 49, 7, 42], ⟨236, true, (32209/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [26, 28, 10, 23, 50, 8, 43], ⟨237, true, (245031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [26, 35, 42, 1, 16, 34, 22], ⟨679, true, (123969/1000000)⟩⟩]
def state54 : List Endpoint := [⟨679, true, (123969/1000000)⟩, ⟨237, true, (245031/1000000)⟩, ⟨236, true, (32209/250000)⟩, ⟨468, true, (53291/250000)⟩, ⟨356, true, (344079/1000000)⟩, ⟨146, true, (87399/500000)⟩, ⟨367, true, (158079/1000000)⟩, ⟨346, true, (25559/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 38, [49, 46, 3], ⟨48, true, (99791/250000)⟩⟩, ⟨.polynomial 58, [2, 45, 38], ⟨235, true, (431031/1000000)⟩⟩, ⟨.polynomial 45, [44, 43, 2], ⟨279, true, (309969/1000000)⟩⟩, ⟨.polynomial 16, [7, 36, 34, 43, 40, 8, 29], ⟨367, true, (39521/250000)⟩⟩, ⟨.polynomial 31, [41, 0, 35], ⟨356, true, (86021/250000)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (86021/250000)⟩, ⟨367, true, (39521/250000)⟩, ⟨279, true, (309969/1000000)⟩, ⟨235, true, (431031/1000000)⟩, ⟨48, true, (99791/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305209/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-99791/250000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-431031/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-21251/62500),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((715731/1000000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-119209/1000000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-86021/250000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-309969/1000000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (99791/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((99791/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (431031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((431031/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (21251/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((21251/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (715731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((715731/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (86021/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((86021/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (309969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((309969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((123873/1000000),(21083/40000)), ((123623/1000000),(443357/1000000)), ((277327/500000),(174871/200000)), ((260729/500000),(54003/62500)), ((260729/500000),(174871/200000)), ((106207/200000),(876129/1000000)), ((216623/1000000),(8286/15625)), ((216873/1000000),(552727/1000000)), ((116909/250000),(195347/250000)), ((19267/31250),(220/251)), ((726101/1000000),1), ((123873/1000000),(93009/200000)), ((123623/1000000),(133593/250000)), ((703677/1000000),1)]

def box0 : Box := [((31/251),(528279/1000000)), ((31/251),(55683/125000)), ((69317/125000),(220/251)), ((520289/1000000),(220/251)), ((463521/1000000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(64149/100000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((719109/1000000),1), ((31/251),(477331/1000000)), ((31/251),(536479/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(528279/1000000)⟩, ⟨1,3,true,(520289/1000000)⟩, ⟨1,11,false,(477331/1000000)⟩, ⟨2,10,true,(719109/1000000)⟩, ⟨3,1,false,(55683/125000)⟩, ⟨3,2,true,(69317/125000)⟩, ⟨4,4,true,(463521/1000000)⟩, ⟨4,12,false,(536479/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(528279/1000000)), ((31/251),(55683/125000)), ((69317/125000),(220/251)), ((520289/1000000),(173039/200000)), ((463521/1000000),(220/251)), ((529671/1000000),(220/251)), ((43301/200000),(532411/1000000)), ((43301/200000),(153019/250000)), ((188057/500000),(156699/200000)), ((614447/1000000),(220/251)), ((72341/100000),1), ((31/251),(477331/1000000)), ((31/251),(536479/1000000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(72341/100000)⟩, ⟨6,3,false,(173039/200000)⟩, ⟨7,6,true,(79157/500000)⟩, ⟨8,7,false,(153019/250000)⟩, ⟨9,9,true,(614447/1000000)⟩, ⟨10,6,true,(43301/200000)⟩, ⟨11,8,false,(156699/200000)⟩, ⟨12,6,false,(532411/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(528279/1000000)), ((61779/500000),(55683/125000)), ((69317/125000),(874611/1000000)), ((520289/1000000),(173039/200000)), ((520289/1000000),(874611/1000000)), ((530819/1000000),(876183/1000000)), ((43301/200000),(532411/1000000)), ((43301/200000),(153019/250000)), ((216737/500000),(156699/200000)), ((614447/1000000),(220/251)), ((72341/100000),1), ((31/251),(477331/1000000)), ((61779/500000),(536479/1000000)), ((702049/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(216737/500000)⟩, ⟨14,2,false,(874611/1000000)⟩, ⟨15,4,false,(874611/1000000)⟩, ⟨16,5,false,(876183/1000000)⟩, ⟨17,12,true,(61779/500000)⟩, ⟨18,1,true,(61779/500000)⟩, ⟨19,4,true,(520289/1000000)⟩, ⟨20,5,true,(530819/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61913/500000),(263609/500000)), ((123611/1000000),(55683/125000)), ((69317/125000),(874611/1000000)), ((520931/1000000),(173039/200000)), ((520289/1000000),(874611/1000000)), ((530819/1000000),(876183/1000000)), ((43301/200000),(532411/1000000)), ((43301/200000),(559991/1000000)), ((455447/1000000),(156699/200000)), ((614447/1000000),(220/251)), ((72341/100000),1), ((31/251),(466031/1000000)), ((123611/1000000),(536479/1000000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨21,8,true,(455447/1000000)⟩, ⟨22,7,false,(559991/1000000)⟩, ⟨23,0,true,(61913/500000)⟩, ⟨24,1,true,(123611/1000000)⟩, ⟨0,0,false,(263609/500000)⟩, ⟨1,3,true,(520931/1000000)⟩, ⟨1,11,false,(466031/1000000)⟩, ⟨25,12,true,(123611/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61913/500000),(263609/500000)), ((123611/1000000),(22179/50000)), ((277321/500000),(218639/250000)), ((520931/1000000),(864209/1000000)), ((520289/1000000),(874611/1000000)), ((530819/1000000),(438083/500000)), ((43301/200000),(532411/1000000)), ((43301/200000),(559991/1000000)), ((455447/1000000),(156699/200000)), ((614447/1000000),(220/251)), ((5807/8000),1), ((61917/500000),(466031/1000000)), ((123611/1000000),(106919/200000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨26,11,true,(61917/500000)⟩, ⟨3,1,false,(22179/50000)⟩, ⟨3,2,true,(277321/500000)⟩, ⟨4,12,false,(106919/200000)⟩, ⟨5,2,false,(218639/250000)⟩, ⟨5,10,true,(5807/8000)⟩, ⟨6,3,false,(864209/1000000)⟩, ⟨27,5,false,(438083/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61913/500000),(263609/500000)), ((123611/1000000),(22179/50000)), ((277321/500000),(218639/250000)), ((520931/1000000),(864209/1000000)), ((520289/1000000),(874611/1000000)), ((530819/1000000),(438083/500000)), ((216611/1000000),(530503/1000000)), ((216827/1000000),(552923/1000000)), ((466327/1000000),(156321/200000)), ((616071/1000000),(220/251)), ((5807/8000),1), ((61917/500000),(466031/1000000)), ((123611/1000000),(106919/200000)), ((351731/500000),1)]
def cutGroup5 : List Cut := [⟨27,13,true,(351731/500000)⟩, ⟨8,7,false,(552923/1000000)⟩, ⟨28,8,true,(466327/1000000)⟩, ⟨9,9,true,(616071/1000000)⟩, ⟨29,7,true,(216827/1000000)⟩, ⟨10,6,true,(216611/1000000)⟩, ⟨11,8,false,(156321/200000)⟩, ⟨12,6,false,(530503/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123843/1000000),(263609/500000)), ((123623/1000000),(22179/50000)), ((277321/500000),(218597/250000)), ((520931/1000000),(864209/1000000)), ((520931/1000000),(218597/250000)), ((530819/1000000),(876129/1000000)), ((216611/1000000),(530503/1000000)), ((216827/1000000),(552923/1000000)), ((466327/1000000),(156321/200000)), ((616071/1000000),(220/251)), ((5807/8000),1), ((61917/500000),(466031/1000000)), ((123623/1000000),(106919/200000)), ((351731/500000),1)]
def cutGroup6 : List Cut := [⟨30,4,false,(218639/250000)⟩, ⟨31,0,true,(123843/1000000)⟩, ⟨14,2,false,(218597/250000)⟩, ⟨15,4,false,(218597/250000)⟩, ⟨16,5,false,(876129/1000000)⟩, ⟨17,12,true,(123623/1000000)⟩, ⟨18,1,true,(123623/1000000)⟩, ⟨19,4,true,(520931/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123873/1000000),(21083/40000)), ((123623/1000000),(443357/1000000)), ((277327/500000),(218597/250000)), ((260729/500000),(864209/1000000)), ((520931/1000000),(218597/250000)), ((531011/1000000),(876129/1000000)), ((216611/1000000),(530503/1000000)), ((216827/1000000),(552923/1000000)), ((466327/1000000),(156321/200000)), ((616071/1000000),(220/251)), ((5807/8000),1), ((123873/1000000),(93009/200000)), ((123623/1000000),(106919/200000)), ((351731/500000),1)]
def cutGroup7 : List Cut := [⟨20,5,true,(531011/1000000)⟩, ⟨23,0,true,(123873/1000000)⟩, ⟨0,0,false,(21083/40000)⟩, ⟨1,3,true,(260729/500000)⟩, ⟨1,11,false,(93009/200000)⟩, ⟨26,11,true,(123873/1000000)⟩, ⟨3,1,false,(443357/1000000)⟩, ⟨3,2,true,(277327/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123873/1000000),(21083/40000)), ((123623/1000000),(443357/1000000)), ((277327/500000),(218597/250000)), ((260729/500000),(54003/62500)), ((520931/1000000),(218597/250000)), ((531011/1000000),(876129/1000000)), ((216611/1000000),(530503/1000000)), ((216873/1000000),(552727/1000000)), ((116909/250000),(156321/200000)), ((19267/31250),(220/251)), ((726101/1000000),1), ((123873/1000000),(93009/200000)), ((123623/1000000),(133593/250000)), ((703677/1000000),1)]
def cutGroup8 : List Cut := [⟨4,12,false,(133593/250000)⟩, ⟨5,10,true,(726101/1000000)⟩, ⟨6,3,false,(54003/62500)⟩, ⟨27,13,true,(703677/1000000)⟩, ⟨8,7,false,(552727/1000000)⟩, ⟨28,8,true,(116909/250000)⟩, ⟨9,9,true,(19267/31250)⟩, ⟨29,7,true,(216873/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨10,6,true,(216623/1000000)⟩, ⟨11,8,false,(195347/250000)⟩, ⟨12,6,false,(8286/15625)⟩, ⟨14,2,false,(174871/200000)⟩, ⟨15,4,false,(174871/200000)⟩, ⟨19,4,true,(260729/500000)⟩, ⟨20,5,true,(106207/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-148051791713/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-18228239807/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-258901962367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((58463754351/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17124490341/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1500418627/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((209146261/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-19328821721/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-67950092447/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((4209207661/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (1,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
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
  exact ht20

def seeds : List Endpoint := [⟨158, false, (82496913051/100000000000)⟩, ⟨456, false, (130158877851/250000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨359, false, (187683/250000)⟩, ⟨135, false, (174871/200000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨48, false, (29607/40000)⟩, ⟨45, false, (66880312107/100000000000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨13, false, (1027716867/1562500000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨345, true, (25129/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (13395492369/40000000000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (82496913051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((82496913051/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (130158877851/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((130158877851/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (95467739567/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((95467739567/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (187683/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187683/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174871/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174871/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (171874389261749/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((171874389261749/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (410483423371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((410483423371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (187683/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187683/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (164434519107/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((164434519107/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187683/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187683/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (10135445049/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((10135445049/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1027716867/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1027716867/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (29607/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((29607/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (66880312107/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((66880312107/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (832240285841/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((832240285841/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1027716867/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1027716867/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174871/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174871/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (164341805483/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((164341805483/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (13410505417/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((13410505417/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (676474338361/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((676474338361/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (131392505429/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-131392505429/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (104532260433/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-104532260433/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25129/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25129/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (13395492369/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-13395492369/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (526788970011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-526788970011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (3,6,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 34, 24], ⟨137, false, (137671/200000)⟩⟩, ⟨.polynomial 1, [71, 60, 70, 64, 18], ⟨28, true, (25873/250000)⟩⟩, ⟨.polynomial 2, [68, 57, 67, 60, 17], ⟨15, true, (108729/1000000)⟩⟩, ⟨.polynomial 3, [65, 56, 64, 62, 16], ⟨56, true, (122253/1000000)⟩⟩, ⟨.polynomial 4, [74, 37, 70, 53, 13], ⟨38, true, (24373/250000)⟩⟩, ⟨.polynomial 5, [56, 42, 54, 43, 15], ⟨138, true, (57467/500000)⟩⟩, ⟨.polynomial 6, [54, 32, 53, 34, 8], ⟨247, true, (2453/15625)⟩⟩, ⟨.polynomial 7, [46, 33, 45, 35, 9], ⟨347, true, (126309/1000000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (126309/1000000)⟩, ⟨247, true, (2453/15625)⟩, ⟨138, true, (57467/500000)⟩, ⟨38, true, (24373/250000)⟩, ⟨56, true, (122253/1000000)⟩, ⟨15, true, (108729/1000000)⟩, ⟨28, true, (25873/250000)⟩, ⟨137, false, (137671/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 42, 74, 52, 17], ⟨57, true, (60267/500000)⟩⟩, ⟨.polynomial 9, [55, 43, 53, 45, 18], ⟨157, true, (3331/31250)⟩⟩, ⟨.polynomial 10, [75, 33, 65, 46, 22], ⟨139, true, (711/6250)⟩⟩, ⟨.polynomial 11, [58, 42, 53, 49, 19], ⟨146, true, (29677/200000)⟩⟩, ⟨.polynomial 12, [7, 39, 71, 49, 25], ⟨358, true, (99447/1000000)⟩⟩, ⟨.polynomial 13, [44, 72, 43, 10, 7, 9, 30], ⟨168, true, (101451/1000000)⟩⟩, ⟨.polynomial 14, [53, 67, 43, 9, 49, 74, 25], ⟨346, true, (133229/1000000)⟩⟩, ⟨.polynomial 15, [53, 56, 41, 65, 7, 57, 14], ⟨246, true, (100243/1000000)⟩⟩]
def state1 : List Endpoint := [⟨246, true, (100243/1000000)⟩, ⟨346, true, (133229/1000000)⟩, ⟨168, true, (101451/1000000)⟩, ⟨358, true, (99447/1000000)⟩, ⟨146, true, (29677/200000)⟩, ⟨139, true, (711/6250)⟩, ⟨157, true, (3331/31250)⟩, ⟨57, true, (60267/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 10, 69, 54, 76, 47, 32], ⟨468, true, (81/625)⟩⟩, ⟨.polynomial 17, [62, 6, 57, 53, 60, 48, 25], ⟨569, true, (64923/500000)⟩⟩, ⟨.polynomial 18, [70, 44, 52, 65, 62, 56, 20], ⟨237, true, (129411/500000)⟩⟩, ⟨.polynomial 19, [54, 45, 41, 57, 53, 7, 21], ⟨367, true, (185097/1000000)⟩⟩, ⟨.polynomial 20, [56, 81, 17, 5, 85, 49, 37], ⟨146, true, (20187/125000)⟩⟩, ⟨.polynomial 21, [18, 46, 77, 49, 80, 47, 21], ⟨47, true, (15243/125000)⟩⟩, ⟨.polynomial 22, [58, 76, 19, 2, 87, 44, 39], ⟨167, true, (54297/500000)⟩⟩, ⟨.polynomial 23, [90, 19, 68], ⟨25, true, (308253/1000000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (308253/1000000)⟩, ⟨167, true, (54297/500000)⟩, ⟨47, true, (15243/125000)⟩, ⟨146, true, (20187/125000)⟩, ⟨367, true, (185097/1000000)⟩, ⟨237, true, (129411/500000)⟩, ⟨569, true, (64923/500000)⟩, ⟨468, true, (81/625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [41, 15, 58], ⟨37, false, (660821/1000000)⟩⟩, ⟨.polynomial 25, [89, 79, 5], ⟨37, true, (371097/1000000)⟩⟩, ⟨.polynomial 26, [4, 17, 54], ⟨45, true, (167739/500000)⟩⟩, ⟨.polynomial 27, [88, 80, 10], ⟨48, true, (789/2500)⟩⟩, ⟨.polynomial 28, [85, 81, 14], ⟨18, true, (287451/1000000)⟩⟩, ⟨.polynomial 29, [10, 73, 63], ⟨235, true, (222411/500000)⟩⟩, ⟨.polynomial 30, [23, 74, 58], ⟨245, true, (21437/62500)⟩⟩, ⟨.polynomial 31, [76, 71, 13], ⟨259, true, (157923/500000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (157923/500000)⟩, ⟨245, true, (21437/62500)⟩, ⟨235, true, (222411/500000)⟩, ⟨18, true, (287451/1000000)⟩, ⟨48, true, (789/2500)⟩, ⟨45, true, (167739/500000)⟩, ⟨37, true, (371097/1000000)⟩, ⟨37, false, (660821/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [74, 73, 9], ⟨127, true, (147297/500000)⟩⟩, ⟨.polynomial 33, [67, 13, 55], ⟨356, true, (371097/1000000)⟩⟩, ⟨.polynomial 34, [62, 60, 24], ⟨145, true, (18287/62500)⟩⟩, ⟨.polynomial 35, [3, 54], ⟨59, true, (13603/125000)⟩⟩, ⟨.polynomial 36, [101, 11], ⟨17, true, (12347/125000)⟩⟩, ⟨.polynomial 37, [3, 38], ⟨346, true, (91117/500000)⟩⟩, ⟨.polynomial 38, [4, 41], ⟨369, true, (49383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [59, 23, 100, 106, 2, 6, 65], ⟨167, true, (12157/100000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (12157/100000)⟩, ⟨369, true, (49383/500000)⟩, ⟨346, true, (91117/500000)⟩, ⟨17, true, (12347/125000)⟩, ⟨59, true, (13603/125000)⟩, ⟨145, true, (18287/62500)⟩, ⟨356, true, (371097/1000000)⟩, ⟨127, true, (147297/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [58, 2, 101, 104, 37, 76, 5], ⟨156, true, (35343/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 7, 37, 105, 13, 78, 68], ⟨468, true, (46869/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [59, 8, 38, 106, 101, 29], ⟨568, true, (154227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 77, 34, 17, 15, 80, 70], ⟨478, true, (29169/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 78, 35, 18, 99, 33, 67], ⟨179, true, (95861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [20, 25, 99, 109, 100, 34, 0], ⟨169, true, (24081/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 74, 37, 24, 41, 83, 33], ⟨378, true, (237/2500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [60, 5, 100, 108, 20, 106], ⟨56, true, (129349/1000000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (129349/1000000)⟩, ⟨378, true, (237/2500)⟩, ⟨169, true, (24081/250000)⟩, ⟨179, true, (95861/1000000)⟩, ⟨478, true, (29169/250000)⟩, ⟨568, true, (154227/500000)⟩, ⟨468, true, (46869/250000)⟩, ⟨156, true, (35343/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨56, true, (129349/1000000)⟩, ⟨378, true, (237/2500)⟩, ⟨169, true, (24081/250000)⟩, ⟨478, true, (29169/250000)⟩, ⟨568, true, (154227/500000)⟩, ⟨468, true, (46869/250000)⟩, ⟨156, true, (35343/200000)⟩, ⟨167, true, (12157/100000)⟩, ⟨369, true, (49383/500000)⟩, ⟨59, true, (13603/125000)⟩, ⟨356, true, (371097/1000000)⟩, ⟨259, true, (157923/500000)⟩, ⟨245, true, (21437/62500)⟩, ⟨235, true, (222411/500000)⟩, ⟨18, true, (287451/1000000)⟩, ⟨25, true, (308253/1000000)⟩, ⟨47, true, (15243/125000)⟩, ⟨146, true, (20187/125000)⟩, ⟨367, true, (185097/1000000)⟩, ⟨237, true, (129411/500000)⟩, ⟨168, true, (101451/1000000)⟩, ⟨358, true, (99447/1000000)⟩, ⟨139, true, (711/6250)⟩, ⟨157, true, (3331/31250)⟩, ⟨347, true, (126309/1000000)⟩, ⟨247, true, (2453/15625)⟩, ⟨138, true, (57467/500000)⟩, ⟨38, true, (24373/250000)⟩, ⟨15, true, (108729/1000000)⟩, ⟨28, true, (25873/250000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨359, false, (187683/250000)⟩, ⟨135, false, (174871/200000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨48, false, (29607/40000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨345, true, (25129/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 14, 16, 17, 18, 19, 24, 26, 27, 28, 29, 34, 35, 37, 38, 40, 41, 42, 43, 45, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 97, 101, 103, 107, 109, 112, 113, 114, 115, 116, 118] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [42, 5, 68, 71, 44, 60, 21], ⟨356, false, (125271/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [43, 6, 69, 72, 41, 53], ⟨568, false, (644279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 6, 70, 2, 79, 15, 69], ⟨236, true, (26069/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [41, 59, 67, 22, 80, 47], ⟨37, false, (323103/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [42, 60, 68, 23, 19, 78], ⟨57, true, (62079/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [43, 61, 69, 24, 34, 32, 45], ⟨78, false, (317081/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [43, 60, 69, 3, 31, 30, 57], ⟨467, true, (106757/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [44, 61, 70, 4, 18, 62, 57], ⟨569, true, (18851/125000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (18851/125000)⟩, ⟨467, true, (106757/1000000)⟩, ⟨78, false, (317081/500000)⟩, ⟨57, true, (62079/500000)⟩, ⟨37, false, (323103/500000)⟩, ⟨236, true, (26069/200000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨356, false, (125271/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 16, 69, 5, 84, 81, 77], ⟨16, true, (116041/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [43, 16, 71, 72, 76, 35, 10], ⟨368, true, (96223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [9, 59, 28, 66, 43, 64], ⟨137, false, (300451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [10, 60, 29, 67, 33, 61, 13], ⟨179, true, (3863/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 35, 63, 65, 83, 12, 3], ⟨67, true, (10457/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [44, 36, 64, 66, 25, 79], ⟨247, true, (169459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 37, 65, 67, 72, 35, 40], ⟨378, true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [46, 38, 66, 68, 20, 19, 35], ⟨678, true, (160991/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (160991/1000000)⟩, ⟨378, true, (98529/1000000)⟩, ⟨247, true, (169459/1000000)⟩, ⟨67, true, (10457/100000)⟩, ⟨179, true, (3863/40000)⟩, ⟨137, false, (300451/500000)⟩, ⟨368, true, (96223/1000000)⟩, ⟨16, true, (116041/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [14, 0, 64, 65, 44, 7, 30], ⟨17, true, (67791/500000)⟩⟩, ⟨.polynomial 39, [92, 17, 82], ⟨25, true, (315349/1000000)⟩⟩, ⟨.polynomial 40, [93, 5, 80], ⟨27, true, (29057/100000)⟩⟩, ⟨.polynomial 41, [91, 10, 73], ⟨13, true, (302041/1000000)⟩⟩, ⟨.polynomial 42, [36, 15, 73], ⟨45, true, (169551/500000)⟩⟩, ⟨.polynomial 43, [92, 89, 26], ⟨48, true, (93369/250000)⟩⟩, ⟨.polynomial 44, [13, 90, 42], ⟨18, true, (77623/250000)⟩⟩, ⟨.polynomial 45, [20, 86, 77], ⟨123, true, (63269/200000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (63269/200000)⟩, ⟨18, true, (77623/250000)⟩, ⟨48, true, (93369/250000)⟩, ⟨45, true, (169551/500000)⟩, ⟨13, true, (302041/1000000)⟩, ⟨27, true, (29057/100000)⟩, ⟨25, true, (315349/1000000)⟩, ⟨17, true, (67791/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [10, 88, 77], ⟨245, true, (355459/1000000)⟩⟩, ⟨.polynomial 47, [90, 88, 31], ⟨125, true, (72543/200000)⟩⟩, ⟨.polynomial 48, [91, 87, 18], ⟨259, true, (42101/125000)⟩⟩, ⟨.polynomial 49, [80, 20, 76], ⟨456, true, (292757/1000000)⟩⟩, ⟨.polynomial 50, [77, 76, 12], ⟨568, true, (346991/1000000)⟩⟩, ⟨.polynomial 2, [103, 98, 9, 38, 72], ⟨15, true, (117047/1000000)⟩⟩, ⟨.polynomial 51, [25, 98, 100, 17, 24], ⟨56, true, (33161/250000)⟩⟩, ⟨.polynomial 4, [108, 52, 105, 98, 69], ⟨38, true, (98291/1000000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (98291/1000000)⟩, ⟨56, true, (33161/250000)⟩, ⟨15, true, (117047/1000000)⟩, ⟨568, true, (346991/1000000)⟩, ⟨456, true, (292757/1000000)⟩, ⟨259, true, (42101/125000)⟩, ⟨125, true, (72543/200000)⟩, ⟨245, true, (355459/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [8, 90, 99, 91, 71], ⟨138, true, (3759/31250)⟩⟩, ⟨.polynomial 6, [8, 84, 99, 86, 64], ⟨247, true, (10743/62500)⟩⟩, ⟨.polynomial 8, [16, 90, 108, 98, 72], ⟨57, true, (125037/1000000)⟩⟩, ⟨.polynomial 9, [9, 91, 99, 92, 73], ⟨157, true, (110039/1000000)⟩⟩, ⟨.polynomial 10, [16, 86, 105, 93, 77], ⟨139, true, (58509/500000)⟩⟩, ⟨.polynomial 12, [5, 89, 107, 95, 79], ⟨358, true, (24887/250000)⟩⟩, ⟨.polynomial 15, [97, 100, 89, 35, 62, 101, 27], ⟨246, true, (30153/250000)⟩⟩, ⟨.polynomial 52, [18, 29, 91, 111, 17, 49, 79], ⟨346, true, (102653/500000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (102653/500000)⟩, ⟨246, true, (30153/250000)⟩, ⟨358, true, (24887/250000)⟩, ⟨139, true, (58509/500000)⟩, ⟨157, true, (110039/1000000)⟩, ⟨57, true, (125037/1000000)⟩, ⟨247, true, (10743/62500)⟩, ⟨138, true, (3759/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨346, true, (102653/500000)⟩, ⟨246, true, (30153/250000)⟩, ⟨358, true, (24887/250000)⟩, ⟨139, true, (58509/500000)⟩, ⟨157, true, (110039/1000000)⟩, ⟨57, true, (125037/1000000)⟩, ⟨247, true, (10743/62500)⟩, ⟨138, true, (3759/31250)⟩, ⟨38, true, (98291/1000000)⟩, ⟨56, true, (33161/250000)⟩, ⟨15, true, (117047/1000000)⟩, ⟨568, true, (346991/1000000)⟩, ⟨456, true, (292757/1000000)⟩, ⟨259, true, (42101/125000)⟩, ⟨18, true, (77623/250000)⟩, ⟨48, true, (93369/250000)⟩, ⟨13, true, (302041/1000000)⟩, ⟨27, true, (29057/100000)⟩, ⟨17, true, (67791/500000)⟩, ⟨678, true, (160991/1000000)⟩, ⟨378, true, (98529/1000000)⟩, ⟨67, true, (10457/100000)⟩, ⟨179, true, (3863/40000)⟩, ⟨16, true, (116041/1000000)⟩, ⟨78, false, (317081/500000)⟩, ⟨37, false, (323103/500000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨478, true, (29169/250000)⟩, ⟨156, true, (35343/200000)⟩, ⟨356, true, (371097/1000000)⟩, ⟨235, true, (222411/500000)⟩, ⟨146, true, (20187/125000)⟩, ⟨347, true, (126309/1000000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨359, false, (187683/250000)⟩, ⟨135, false, (174871/200000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨48, false, (29607/40000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨345, true, (25129/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 23, 24, 25, 27, 28, 31, 34, 36, 38, 43, 46, 50, 53, 57, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [30, 54, 59, 69, 67, 62, 34], ⟨237, true, (291129/1000000)⟩⟩, ⟨.polynomial 19, [30, 55, 53, 63, 60, 32, 35], ⟨367, true, (41119/200000)⟩⟩, ⟨.polynomial 20, [62, 76, 12, 2, 18, 14, 49], ⟨146, true, (46129/250000)⟩⟩, ⟨.polynomial 21, [13, 30, 17, 59, 76, 57, 36], ⟨47, true, (129791/1000000)⟩⟩, ⟨.polynomial 53, [6, 27, 77, 61, 12, 32, 51], ⟨168, true, (106893/1000000)⟩⟩, ⟨.polynomial 22, [65, 26, 15, 3, 21, 57, 52], ⟨167, true, (24501/200000)⟩⟩, ⟨.polynomial 23, [83, 15, 74], ⟨25, true, (79661/250000)⟩⟩, ⟨.polynomial 25, [82, 28, 5], ⟨37, true, (80633/200000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (80633/200000)⟩, ⟨25, true, (79661/250000)⟩, ⟨167, true, (24501/200000)⟩, ⟨168, true, (106893/1000000)⟩, ⟨47, true, (129791/1000000)⟩, ⟨146, true, (46129/250000)⟩, ⟨367, true, (41119/200000)⟩, ⟨237, true, (291129/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [31, 79, 3], ⟨18, true, (157967/500000)⟩⟩, ⟨.polynomial 29, [8, 76, 68], ⟨235, true, (477129/1000000)⟩⟩, ⟨.polynomial 30, [16, 77, 66], ⟨245, true, (5592/15625)⟩⟩, ⟨.polynomial 32, [77, 76, 5], ⟨127, true, (61701/200000)⟩⟩, ⟨.polynomial 33, [71, 10, 64], ⟨356, true, (78319/200000)⟩⟩, ⟨.polynomial 34, [69, 67, 17], ⟨145, true, (296039/1000000)⟩⟩, ⟨.polynomial 54, [31, 38], ⟨28, true, (27611/250000)⟩⟩, ⟨.polynomial 35, [28, 64], ⟨59, true, (116047/1000000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (116047/1000000)⟩, ⟨28, true, (27611/250000)⟩, ⟨145, true, (296039/1000000)⟩, ⟨356, true, (78319/200000)⟩, ⟨127, true, (61701/200000)⟩, ⟨245, true, (5592/15625)⟩, ⟨235, true, (477129/1000000)⟩, ⟨18, true, (157967/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [3, 51], ⟨369, true, (104221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 18, 91, 94, 35, 5, 71], ⟨167, true, (130219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 18, 92, 93, 28, 78, 4], ⟨156, true, (183541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 6, 28, 94, 34, 80, 74], ⟨468, true, (27327/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [67, 79, 25, 12, 35, 81, 75], ⟨478, true, (7677/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [46, 19, 42, 96, 93, 24, 43], ⟨169, true, (97401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 2, 93, 96, 69, 85, 24], ⟨356, false, (626343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 34, 94, 32, 102, 13, 93], ⟨236, true, (66887/500000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (66887/500000)⟩, ⟨356, false, (626343/1000000)⟩, ⟨169, true, (97401/1000000)⟩, ⟨478, true, (7677/62500)⟩, ⟨468, true, (27327/125000)⟩, ⟨156, true, (183541/1000000)⟩, ⟨167, true, (130219/1000000)⟩, ⟨369, true, (104221/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [48, 43, 95, 45, 29, 97], ⟨56, true, (132773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [66, 84, 92, 24, 18, 101], ⟨57, true, (25089/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [67, 85, 93, 25, 11, 34, 69], ⟨78, false, (316601/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [67, 84, 93, 3, 33, 59, 81], ⟨467, true, (108863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [68, 85, 94, 4, 41, 86, 81], ⟨569, true, (38443/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 12, 93, 5, 107, 45, 101], ⟨16, true, (23779/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [67, 12, 95, 96, 100, 37, 50], ⟨368, true, (97457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [8, 83, 29, 90, 67, 88], ⟨137, false, (600897/1000000)⟩⟩]
def state14 : List Endpoint := [⟨137, false, (600897/1000000)⟩, ⟨368, true, (97457/1000000)⟩, ⟨16, true, (23779/200000)⟩, ⟨569, true, (38443/250000)⟩, ⟨467, true, (108863/1000000)⟩, ⟨78, false, (316601/500000)⟩, ⟨57, true, (25089/200000)⟩, ⟨56, true, (132773/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨137, false, (600897/1000000)⟩, ⟨368, true, (97457/1000000)⟩, ⟨16, true, (23779/200000)⟩, ⟨569, true, (38443/250000)⟩, ⟨467, true, (108863/1000000)⟩, ⟨78, false, (316601/500000)⟩, ⟨57, true, (25089/200000)⟩, ⟨56, true, (132773/1000000)⟩, ⟨236, true, (66887/500000)⟩, ⟨356, false, (626343/1000000)⟩, ⟨169, true, (97401/1000000)⟩, ⟨478, true, (7677/62500)⟩, ⟨468, true, (27327/125000)⟩, ⟨156, true, (183541/1000000)⟩, ⟨167, true, (130219/1000000)⟩, ⟨59, true, (116047/1000000)⟩, ⟨356, true, (78319/200000)⟩, ⟨245, true, (5592/15625)⟩, ⟨235, true, (477129/1000000)⟩, ⟨18, true, (157967/500000)⟩, ⟨168, true, (106893/1000000)⟩, ⟨47, true, (129791/1000000)⟩, ⟨146, true, (46129/250000)⟩, ⟨367, true, (41119/200000)⟩, ⟨358, true, (24887/250000)⟩, ⟨139, true, (58509/500000)⟩, ⟨157, true, (110039/1000000)⟩, ⟨138, true, (3759/31250)⟩, ⟨15, true, (117047/1000000)⟩, ⟨568, true, (346991/1000000)⟩, ⟨37, false, (323103/500000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨347, true, (126309/1000000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨135, false, (174871/200000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨48, false, (29607/40000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨345, true, (25129/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 23, 27, 28, 29, 30, 34, 35, 36, 39, 42, 43, 57, 58, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 51, 23, 58, 25, 52, 10], ⟨179, true, (97219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 27, 54, 56, 74, 8, 3], ⟨67, true, (52897/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [36, 28, 55, 57, 19, 70], ⟨247, true, (172361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [37, 29, 56, 58, 63, 27, 30], ⟨378, true, (12449/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 30, 57, 59, 16, 33, 24], ⟨678, true, (89713/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [36, 0, 55, 56, 33, 7, 24], ⟨17, true, (73011/500000)⟩⟩, ⟨.polynomial 39, [82, 13, 73], ⟨25, true, (318773/1000000)⟩⟩, ⟨.polynomial 40, [83, 5, 71], ⟨27, true, (145897/500000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (145897/500000)⟩, ⟨25, true, (318773/1000000)⟩, ⟨17, true, (73011/500000)⟩, ⟨678, true, (89713/500000)⟩, ⟨378, true, (12449/125000)⟩, ⟨247, true, (172361/1000000)⟩, ⟨67, true, (52897/500000)⟩, ⟨179, true, (97219/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [82, 10, 64], ⟨13, true, (60979/200000)⟩⟩, ⟨.polynomial 42, [30, 15, 64], ⟨45, true, (87059/250000)⟩⟩, ⟨.polynomial 43, [83, 80, 22], ⟨48, true, (50577/125000)⟩⟩, ⟨.polynomial 44, [13, 81, 31], ⟨18, true, (79697/250000)⟩⟩, ⟨.polynomial 45, [20, 77, 68], ⟨123, true, (159887/500000)⟩⟩, ⟨.polynomial 46, [10, 79, 68], ⟨245, true, (358361/1000000)⟩⟩, ⟨.polynomial 47, [81, 79, 27], ⟨125, true, (369541/1000000)⟩⟩, ⟨.polynomial 48, [82, 78, 18], ⟨259, true, (84943/250000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (84943/250000)⟩, ⟨125, true, (369541/1000000)⟩, ⟨245, true, (358361/1000000)⟩, ⟨123, true, (159887/500000)⟩, ⟨18, true, (79697/250000)⟩, ⟨48, true, (50577/125000)⟩, ⟨45, true, (87059/250000)⟩, ⟨13, true, (60979/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [81, 80, 30], ⟨127, true, (316219/1000000)⟩⟩, ⟨.polynomial 49, [72, 21, 68], ⟨456, true, (294863/1000000)⟩⟩, ⟨.polynomial 50, [69, 68, 13], ⟨568, true, (182713/500000)⟩⟩, ⟨.polynomial 2, [94, 90, 10, 34, 64], ⟨15, true, (60033/500000)⟩⟩, ⟨.polynomial 51, [26, 90, 92, 18, 25], ⟨56, true, (16797/125000)⟩⟩, ⟨.polynomial 4, [99, 45, 96, 90, 61], ⟨38, true, (1536/15625)⟩⟩, ⟨.polynomial 5, [9, 82, 91, 83, 63], ⟨138, true, (6039/50000)⟩⟩, ⟨.polynomial 6, [9, 76, 91, 78, 57], ⟨247, true, (172453/1000000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (172453/1000000)⟩, ⟨138, true, (6039/50000)⟩, ⟨38, true, (1536/15625)⟩, ⟨56, true, (16797/125000)⟩, ⟨15, true, (60033/500000)⟩, ⟨568, true, (182713/500000)⟩, ⟨456, true, (294863/1000000)⟩, ⟨127, true, (316219/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [17, 82, 99, 90, 64], ⟨57, true, (125461/1000000)⟩⟩, ⟨.polynomial 9, [10, 83, 91, 84, 65], ⟨157, true, (22177/200000)⟩⟩, ⟨.polynomial 10, [17, 78, 97, 85, 69], ⟨139, true, (58711/500000)⟩⟩, ⟨.polynomial 12, [5, 81, 99, 87, 71], ⟨358, true, (99549/1000000)⟩⟩, ⟨.polynomial 56, [84, 12, 38, 46, 1, 95, 65], ⟨369, true, (54199/500000)⟩⟩, ⟨.polynomial 15, [90, 93, 82, 37, 61, 94, 29], ⟨246, true, (15143/125000)⟩⟩, ⟨.polynomial 52, [20, 31, 84, 104, 19, 46, 72], ⟨346, true, (14341/62500)⟩⟩, ⟨.polynomial 18, [49, 84, 89, 99, 97, 92, 65], ⟨237, true, (297423/1000000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (297423/1000000)⟩, ⟨346, true, (14341/62500)⟩, ⟨246, true, (15143/125000)⟩, ⟨369, true, (54199/500000)⟩, ⟨358, true, (99549/1000000)⟩, ⟨139, true, (58711/500000)⟩, ⟨157, true, (22177/200000)⟩, ⟨57, true, (125461/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 19, [48, 85, 83, 93, 90, 54, 66], ⟨367, true, (107037/500000)⟩⟩, ⟨.polynomial 20, [92, 106, 13, 2, 24, 15, 79], ⟨146, true, (190231/1000000)⟩⟩, ⟨.polynomial 21, [14, 45, 22, 89, 106, 87, 67], ⟨47, true, (2641/20000)⟩⟩, ⟨.polynomial 53, [7, 37, 107, 91, 13, 48, 81], ⟨168, true, (26997/250000)⟩⟩, ⟨.polynomial 23, [112, 15, 103], ⟨25, true, (40047/125000)⟩⟩, ⟨.polynomial 25, [111, 35, 4], ⟨37, true, (103217/250000)⟩⟩, ⟨.polynomial 28, [40, 108, 2], ⟨18, true, (319883/1000000)⟩⟩, ⟨.polynomial 29, [7, 105, 97], ⟨235, true, (483423/1000000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (483423/1000000)⟩, ⟨18, true, (319883/1000000)⟩, ⟨37, true, (103217/250000)⟩, ⟨25, true, (40047/125000)⟩, ⟨168, true, (26997/250000)⟩, ⟨47, true, (2641/20000)⟩, ⟨146, true, (190231/1000000)⟩, ⟨367, true, (107037/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨235, true, (483423/1000000)⟩, ⟨18, true, (319883/1000000)⟩, ⟨37, true, (103217/250000)⟩, ⟨25, true, (40047/125000)⟩, ⟨168, true, (26997/250000)⟩, ⟨47, true, (2641/20000)⟩, ⟨146, true, (190231/1000000)⟩, ⟨367, true, (107037/500000)⟩, ⟨237, true, (297423/1000000)⟩, ⟨346, true, (14341/62500)⟩, ⟨246, true, (15143/125000)⟩, ⟨369, true, (54199/500000)⟩, ⟨358, true, (99549/1000000)⟩, ⟨139, true, (58711/500000)⟩, ⟨157, true, (22177/200000)⟩, ⟨57, true, (125461/1000000)⟩, ⟨247, true, (172453/1000000)⟩, ⟨138, true, (6039/50000)⟩, ⟨38, true, (1536/15625)⟩, ⟨56, true, (16797/125000)⟩, ⟨15, true, (60033/500000)⟩, ⟨568, true, (182713/500000)⟩, ⟨127, true, (316219/1000000)⟩, ⟨259, true, (84943/250000)⟩, ⟨48, true, (50577/125000)⟩, ⟨13, true, (60979/200000)⟩, ⟨27, true, (145897/500000)⟩, ⟨17, true, (73011/500000)⟩, ⟨678, true, (89713/500000)⟩, ⟨378, true, (12449/125000)⟩, ⟨67, true, (52897/500000)⟩, ⟨179, true, (97219/1000000)⟩, ⟨78, false, (316601/500000)⟩, ⟨37, false, (323103/500000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨347, true, (126309/1000000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨135, false, (174871/200000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨48, false, (29607/40000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨345, true, (25129/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 29, 31, 32, 34, 35, 36, 38, 39, 45, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [16, 69, 58], ⟨245, true, (358453/1000000)⟩⟩, ⟨.polynomial 33, [62, 8, 55], ⟨356, true, (200037/500000)⟩⟩, ⟨.polynomial 34, [60, 58, 16], ⟨145, true, (59377/200000)⟩⟩, ⟨.polynomial 54, [29, 35], ⟨28, true, (111183/1000000)⟩⟩, ⟨.polynomial 35, [27, 55], ⟨59, true, (29267/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [57, 15, 81, 84, 32, 27, 61], ⟨167, true, (66591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 15, 82, 83, 26, 68, 3], ⟨156, true, (46493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 5, 26, 84, 31, 70, 64], ⟨468, true, (3681/15625)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (3681/15625)⟩, ⟨156, true, (46493/250000)⟩, ⟨167, true, (66591/500000)⟩, ⟨59, true, (29267/250000)⟩, ⟨28, true, (111183/1000000)⟩, ⟨145, true, (59377/200000)⟩, ⟨356, true, (200037/500000)⟩, ⟨245, true, (358453/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 69, 23, 10, 32, 71, 65], ⟨478, true, (1971/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [42, 16, 39, 86, 83, 22, 40], ⟨169, true, (19521/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 2, 83, 86, 59, 75, 22], ⟨356, false, (313171/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 32, 84, 30, 92, 11, 83], ⟨236, true, (134443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [44, 40, 85, 42, 27, 87], ⟨56, true, (67189/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [56, 74, 82, 21, 16, 91], ⟨57, true, (125659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [57, 75, 83, 22, 10, 32, 59], ⟨78, false, (633109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [57, 74, 83, 3, 31, 50, 71], ⟨467, true, (108943/1000000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (108943/1000000)⟩, ⟨78, false, (633109/1000000)⟩, ⟨57, true, (125659/1000000)⟩, ⟨56, true, (67189/500000)⟩, ⟨236, true, (134443/1000000)⟩, ⟨356, false, (313171/500000)⟩, ⟨169, true, (19521/200000)⟩, ⟨478, true, (1971/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [58, 75, 84, 4, 39, 76, 71], ⟨569, true, (154191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 28, 83, 5, 97, 42, 91], ⟨16, true, (119249/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [57, 12, 85, 86, 90, 35, 47], ⟨368, true, (24417/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [8, 73, 26, 80, 57, 78], ⟨137, false, (9389/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 74, 27, 81, 33, 75, 10], ⟨179, true, (97309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 35, 77, 79, 97, 8, 3], ⟨67, true, (4247/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [59, 36, 78, 80, 21, 93], ⟨247, true, (172471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [60, 37, 79, 81, 86, 35, 40], ⟨378, true, (12461/125000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (12461/125000)⟩, ⟨247, true, (172471/1000000)⟩, ⟨67, true, (4247/40000)⟩, ⟨179, true, (97309/1000000)⟩, ⟨137, false, (9389/15625)⟩, ⟨368, true, (24417/250000)⟩, ⟨16, true, (119249/1000000)⟩, ⟨569, true, (154191/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 38, 80, 82, 16, 45, 28], ⟨678, true, (37557/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [59, 0, 78, 79, 45, 7, 26], ⟨17, true, (4639/31250)⟩⟩, ⟨.polynomial 39, [105, 13, 96], ⟨25, true, (160189/500000)⟩⟩, ⟨.polynomial 40, [106, 5, 94], ⟨27, true, (11687/40000)⟩⟩, ⟨.polynomial 41, [105, 10, 87], ⟨13, true, (305249/1000000)⟩⟩, ⟨.polynomial 57, [106, 7, 36], ⟨37, true, (413249/1000000)⟩⟩, ⟨.polynomial 42, [35, 16, 88], ⟨45, true, (350709/1000000)⟩⟩, ⟨.polynomial 43, [107, 104, 23], ⟨48, true, (26349/62500)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (26349/62500)⟩, ⟨45, true, (350709/1000000)⟩, ⟨37, true, (413249/1000000)⟩, ⟨13, true, (305249/1000000)⟩, ⟨27, true, (11687/40000)⟩, ⟨25, true, (160189/500000)⟩, ⟨17, true, (4639/31250)⟩, ⟨678, true, (37557/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨48, true, (26349/62500)⟩, ⟨45, true, (350709/1000000)⟩, ⟨37, true, (413249/1000000)⟩, ⟨13, true, (305249/1000000)⟩, ⟨27, true, (11687/40000)⟩, ⟨25, true, (160189/500000)⟩, ⟨17, true, (4639/31250)⟩, ⟨678, true, (37557/200000)⟩, ⟨378, true, (12461/125000)⟩, ⟨247, true, (172471/1000000)⟩, ⟨67, true, (4247/40000)⟩, ⟨179, true, (97309/1000000)⟩, ⟨137, false, (9389/15625)⟩, ⟨368, true, (24417/250000)⟩, ⟨16, true, (119249/1000000)⟩, ⟨569, true, (154191/1000000)⟩, ⟨467, true, (108943/1000000)⟩, ⟨78, false, (633109/1000000)⟩, ⟨57, true, (125659/1000000)⟩, ⟨236, true, (134443/1000000)⟩, ⟨356, false, (313171/500000)⟩, ⟨169, true, (19521/200000)⟩, ⟨478, true, (1971/15625)⟩, ⟨156, true, (46493/250000)⟩, ⟨167, true, (66591/500000)⟩, ⟨59, true, (29267/250000)⟩, ⟨356, true, (200037/500000)⟩, ⟨235, true, (483423/1000000)⟩, ⟨168, true, (26997/250000)⟩, ⟨146, true, (190231/1000000)⟩, ⟨358, true, (99549/1000000)⟩, ⟨38, true, (1536/15625)⟩, ⟨37, false, (323103/500000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨347, true, (126309/1000000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 30, 32, 36, 38, 44, 50, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [14, 69, 28], ⟨18, true, (320237/1000000)⟩⟩, ⟨.polynomial 45, [20, 65, 57], ⟨123, true, (320443/1000000)⟩⟩, ⟨.polynomial 46, [11, 67, 57], ⟨245, true, (358471/1000000)⟩⟩, ⟨.polynomial 47, [69, 67, 26], ⟨125, true, (92993/250000)⟩⟩, ⟨.polynomial 48, [70, 66, 19], ⟨259, true, (340191/1000000)⟩⟩, ⟨.polynomial 55, [69, 68, 29], ⟨127, true, (159591/500000)⟩⟩, ⟨.polynomial 49, [61, 22, 57], ⟨456, true, (294943/1000000)⟩⟩, ⟨.polynomial 50, [58, 57, 14], ⟨568, true, (74757/200000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (74757/200000)⟩, ⟨456, true, (294943/1000000)⟩, ⟨127, true, (159591/500000)⟩, ⟨259, true, (340191/1000000)⟩, ⟨125, true, (92993/250000)⟩, ⟨245, true, (358471/1000000)⟩, ⟨123, true, (320443/1000000)⟩, ⟨18, true, (320237/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 2, [82, 78, 11, 33, 53], ⟨15, true, (12049/100000)⟩⟩, ⟨.polynomial 51, [27, 78, 80, 19, 26], ⟨56, true, (26969/200000)⟩⟩, ⟨.polynomial 5, [8, 70, 78, 71, 52], ⟨138, true, (30219/250000)⟩⟩, ⟨.polynomial 6, [8, 64, 78, 66, 47], ⟨247, true, (6899/40000)⟩⟩, ⟨.polynomial 8, [17, 70, 86, 77, 53], ⟨57, true, (6283/50000)⟩⟩, ⟨.polynomial 9, [9, 71, 78, 72, 54], ⟨157, true, (55593/500000)⟩⟩, ⟨.polynomial 10, [17, 66, 84, 73, 58], ⟨139, true, (3671/31250)⟩⟩, ⟨.polynomial 56, [71, 10, 36, 42, 0, 81, 53], ⟨369, true, (54659/500000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (54659/500000)⟩, ⟨139, true, (3671/31250)⟩, ⟨157, true, (55593/500000)⟩, ⟨57, true, (6283/50000)⟩, ⟨247, true, (6899/40000)⟩, ⟨138, true, (30219/250000)⟩, ⟨56, true, (26969/200000)⟩, ⟨15, true, (12049/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [77, 79, 69, 35, 50, 80, 28], ⟨246, true, (121247/1000000)⟩⟩, ⟨.polynomial 52, [18, 30, 71, 90, 17, 43, 60], ⟨346, true, (241479/1000000)⟩⟩, ⟨.polynomial 58, [19, 26, 72, 20, 18, 76, 61], ⟨347, true, (128521/1000000)⟩⟩, ⟨.polynomial 18, [46, 72, 77, 86, 84, 80, 55], ⟨237, true, (5973/20000)⟩⟩, ⟨.polynomial 19, [46, 73, 71, 81, 78, 49, 56], ⟨367, true, (216839/1000000)⟩⟩, ⟨.polynomial 20, [80, 93, 12, 3, 24, 14, 67], ⟨146, true, (192147/1000000)⟩⟩, ⟨.polynomial 21, [13, 44, 21, 77, 93, 75, 57], ⟨47, true, (3319/25000)⟩⟩, ⟨.polynomial 53, [53, 37, 94, 79, 54, 46, 69], ⟨168, true, (54151/500000)⟩⟩]
def state26 : List Endpoint := [⟨168, true, (54151/500000)⟩, ⟨47, true, (3319/25000)⟩, ⟨146, true, (192147/1000000)⟩, ⟨367, true, (216839/1000000)⟩, ⟨237, true, (5973/20000)⟩, ⟨347, true, (128521/1000000)⟩, ⟨346, true, (241479/1000000)⟩, ⟨246, true, (121247/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [99, 14, 90], ⟨25, true, (64169/200000)⟩⟩, ⟨.polynomial 25, [98, 35, 4], ⟨37, true, (208007/500000)⟩⟩, ⟨.polynomial 28, [40, 95, 2], ⟨18, true, (320551/1000000)⟩⟩, ⟨.polynomial 29, [7, 92, 85], ⟨235, true, (9693/20000)⟩⟩, ⟨.polynomial 30, [16, 93, 83], ⟨245, true, (14339/40000)⟩⟩, ⟨.polynomial 33, [87, 8, 80], ⟨356, true, (402839/1000000)⟩⟩, ⟨.polynomial 34, [85, 83, 16], ⟨145, true, (148593/500000)⟩⟩, ⟨.polynomial 54, [35, 48], ⟨28, true, (22271/200000)⟩⟩]
def state27 : List Endpoint := [⟨28, true, (22271/200000)⟩, ⟨145, true, (148593/500000)⟩, ⟨356, true, (402839/1000000)⟩, ⟨245, true, (14339/40000)⟩, ⟨235, true, (9693/20000)⟩, ⟨18, true, (320551/1000000)⟩, ⟨37, true, (208007/500000)⟩, ⟨25, true, (64169/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [27, 80], ⟨59, true, (29303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [82, 16, 105, 108, 39, 27, 86], ⟨167, true, (134033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [81, 16, 106, 107, 25, 93, 3], ⟨156, true, (93167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 5, 25, 108, 35, 95, 89], ⟨468, true, (244387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 94, 23, 10, 36, 96, 90], ⟨478, true, (127949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [69, 16, 47, 110, 107, 22, 48], ⟨169, true, (97641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 30, 107, 28, 115, 10, 106], ⟨236, true, (134573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [80, 97, 104, 19, 14, 113], ⟨57, true, (62859/500000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (62859/500000)⟩, ⟨236, true, (134573/1000000)⟩, ⟨169, true, (97641/1000000)⟩, ⟨478, true, (127949/1000000)⟩, ⟨468, true, (244387/1000000)⟩, ⟨156, true, (93167/500000)⟩, ⟨167, true, (134033/1000000)⟩, ⟨59, true, (29303/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨57, true, (62859/500000)⟩, ⟨236, true, (134573/1000000)⟩, ⟨169, true, (97641/1000000)⟩, ⟨478, true, (127949/1000000)⟩, ⟨468, true, (244387/1000000)⟩, ⟨156, true, (93167/500000)⟩, ⟨167, true, (134033/1000000)⟩, ⟨59, true, (29303/250000)⟩, ⟨28, true, (22271/200000)⟩, ⟨356, true, (402839/1000000)⟩, ⟨245, true, (14339/40000)⟩, ⟨235, true, (9693/20000)⟩, ⟨18, true, (320551/1000000)⟩, ⟨168, true, (54151/500000)⟩, ⟨47, true, (3319/25000)⟩, ⟨146, true, (192147/1000000)⟩, ⟨367, true, (216839/1000000)⟩, ⟨237, true, (5973/20000)⟩, ⟨347, true, (128521/1000000)⟩, ⟨369, true, (54659/500000)⟩, ⟨139, true, (3671/31250)⟩, ⟨157, true, (55593/500000)⟩, ⟨247, true, (6899/40000)⟩, ⟨138, true, (30219/250000)⟩, ⟨56, true, (26969/200000)⟩, ⟨15, true, (12049/100000)⟩, ⟨568, true, (74757/200000)⟩, ⟨259, true, (340191/1000000)⟩, ⟨13, true, (305249/1000000)⟩, ⟨378, true, (12461/125000)⟩, ⟨137, false, (9389/15625)⟩, ⟨356, false, (313171/500000)⟩, ⟨358, true, (99549/1000000)⟩, ⟨38, true, (1536/15625)⟩, ⟨37, false, (323103/500000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 35, 43, 48, 52, 60, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [42, 59, 66, 17, 8, 33, 44], ⟨78, false, (633087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [42, 58, 66, 2, 23, 19, 55], ⟨467, true, (109259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [43, 59, 67, 3, 29, 60, 55], ⟨569, true, (617/4000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 22, 66, 4, 80, 31, 74], ⟨16, true, (119293/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [42, 10, 68, 69, 73, 27, 33], ⟨368, true, (48847/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [36, 57, 21, 64, 25, 58, 7], ⟨179, true, (48661/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 27, 60, 62, 79, 30, 2], ⟨67, true, (4251/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [44, 28, 61, 63, 17, 75], ⟨247, true, (43119/250000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (43119/250000)⟩, ⟨67, true, (4251/40000)⟩, ⟨179, true, (48661/500000)⟩, ⟨368, true, (48847/500000)⟩, ⟨16, true, (119293/1000000)⟩, ⟨569, true, (617/4000)⟩, ⟨467, true, (109259/1000000)⟩, ⟨78, false, (633087/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 29, 62, 64, 69, 40, 31], ⟨378, true, (99707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [46, 30, 63, 65, 13, 35, 22], ⟨678, true, (47931/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [45, 0, 61, 62, 35, 6, 22], ⟨17, true, (1487/10000)⟩⟩, ⟨.polynomial 40, [87, 4, 75], ⟨27, true, (11691/40000)⟩⟩, ⟨.polynomial 41, [86, 8, 69], ⟨13, true, (305293/1000000)⟩⟩, ⟨.polynomial 57, [87, 6, 29], ⟨37, true, (208057/500000)⟩⟩, ⟨.polynomial 42, [28, 14, 70], ⟨45, true, (175739/500000)⟩⟩, ⟨.polynomial 43, [88, 85, 19], ⟨48, true, (430387/1000000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (430387/1000000)⟩, ⟨45, true, (175739/500000)⟩, ⟨37, true, (208057/500000)⟩, ⟨13, true, (305293/1000000)⟩, ⟨27, true, (11691/40000)⟩, ⟨17, true, (1487/10000)⟩, ⟨678, true, (47931/250000)⟩, ⟨378, true, (99707/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [12, 86, 29], ⟨18, true, (64119/200000)⟩⟩, ⟨.polynomial 45, [18, 82, 74], ⟨123, true, (320573/1000000)⟩⟩, ⟨.polynomial 47, [85, 83, 23], ⟨125, true, (186167/500000)⟩⟩, ⟨.polynomial 48, [86, 82, 16], ⟨259, true, (1361/4000)⟩⟩, ⟨.polynomial 55, [85, 84, 26], ⟨127, true, (320033/1000000)⟩⟩, ⟨.polynomial 49, [77, 19, 73], ⟨456, true, (295259/1000000)⟩⟩, ⟨.polynomial 50, [74, 73, 12], ⟨568, true, (94431/250000)⟩⟩, ⟨.polynomial 2, [98, 94, 10, 30, 69], ⟨15, true, (120549/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (120549/1000000)⟩, ⟨568, true, (94431/250000)⟩, ⟨456, true, (295259/1000000)⟩, ⟨127, true, (320033/1000000)⟩, ⟨259, true, (1361/4000)⟩, ⟨125, true, (186167/500000)⟩, ⟨123, true, (320573/1000000)⟩, ⟨18, true, (64119/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 51, [24, 94, 96, 17, 23], ⟨56, true, (16871/125000)⟩⟩, ⟨.polynomial 5, [7, 86, 94, 87, 68], ⟨138, true, (24179/200000)⟩⟩, ⟨.polynomial 9, [7, 85, 92, 86, 68], ⟨157, true, (111231/1000000)⟩⟩, ⟨.polynomial 10, [14, 80, 98, 87, 72], ⟨139, true, (58739/500000)⟩⟩, ⟨.polynomial 56, [85, 8, 30, 39, 0, 95, 67], ⟨369, true, (109493/1000000)⟩⟩, ⟨.polynomial 15, [91, 93, 83, 30, 47, 94, 59], ⟨246, true, (12161/100000)⟩⟩, ⟨.polynomial 52, [15, 25, 85, 104, 14, 39, 74], ⟨346, true, (246953/1000000)⟩⟩, ⟨.polynomial 58, [16, 22, 86, 17, 15, 90, 75], ⟨347, true, (64927/500000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (64927/500000)⟩, ⟨346, true, (246953/1000000)⟩, ⟨246, true, (12161/100000)⟩, ⟨369, true, (109493/1000000)⟩, ⟨139, true, (58739/500000)⟩, ⟨157, true, (111231/1000000)⟩, ⟨138, true, (24179/200000)⟩, ⟨56, true, (16871/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨347, true, (64927/500000)⟩, ⟨346, true, (246953/1000000)⟩, ⟨246, true, (12161/100000)⟩, ⟨369, true, (109493/1000000)⟩, ⟨139, true, (58739/500000)⟩, ⟨157, true, (111231/1000000)⟩, ⟨138, true, (24179/200000)⟩, ⟨56, true, (16871/125000)⟩, ⟨15, true, (120549/1000000)⟩, ⟨568, true, (94431/250000)⟩, ⟨456, true, (295259/1000000)⟩, ⟨127, true, (320033/1000000)⟩, ⟨259, true, (1361/4000)⟩, ⟨18, true, (64119/200000)⟩, ⟨48, true, (430387/1000000)⟩, ⟨13, true, (305293/1000000)⟩, ⟨27, true, (11691/40000)⟩, ⟨17, true, (1487/10000)⟩, ⟨378, true, (99707/1000000)⟩, ⟨247, true, (43119/250000)⟩, ⟨67, true, (4251/40000)⟩, ⟨179, true, (48661/500000)⟩, ⟨16, true, (119293/1000000)⟩, ⟨78, false, (633087/1000000)⟩, ⟨57, true, (62859/500000)⟩, ⟨478, true, (127949/1000000)⟩, ⟨156, true, (93167/500000)⟩, ⟨356, true, (402839/1000000)⟩, ⟨235, true, (9693/20000)⟩, ⟨146, true, (192147/1000000)⟩, ⟨137, false, (9389/15625)⟩, ⟨358, true, (99549/1000000)⟩, ⟨38, true, (1536/15625)⟩, ⟨37, false, (323103/500000)⟩, ⟨568, false, (644279/1000000)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 21, 23, 24, 25, 26, 28, 31, 32, 35, 37, 41, 43, 47, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [28, 53, 58, 67, 65, 61, 36], ⟨237, true, (298889/1000000)⟩⟩, ⟨.polynomial 19, [28, 54, 52, 62, 59, 30, 37], ⟨367, true, (217751/1000000)⟩⟩, ⟨.polynomial 20, [61, 74, 10, 3, 17, 12, 48], ⟨146, true, (193043/1000000)⟩⟩, ⟨.polynomial 21, [11, 28, 16, 58, 74, 56, 38], ⟨47, true, (133073/1000000)⟩⟩, ⟨.polynomial 53, [35, 26, 75, 60, 36, 30, 50], ⟨168, true, (27087/250000)⟩⟩, ⟨.polynomial 23, [80, 12, 71], ⟨25, true, (40121/125000)⟩⟩, ⟨.polynomial 25, [79, 26, 4], ⟨37, true, (208513/500000)⟩⟩, ⟨.polynomial 28, [29, 76, 2], ⟨18, true, (320641/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (320641/1000000)⟩, ⟨37, true, (208513/500000)⟩, ⟨25, true, (40121/125000)⟩, ⟨168, true, (27087/250000)⟩, ⟨47, true, (133073/1000000)⟩, ⟨146, true, (193043/1000000)⟩, ⟨367, true, (217751/1000000)⟩, ⟨237, true, (298889/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 29, [7, 73, 66], ⟨235, true, (484889/1000000)⟩⟩, ⟨.polynomial 33, [67, 7, 60], ⟨356, true, (403751/1000000)⟩⟩, ⟨.polynomial 34, [65, 63, 15], ⟨145, true, (297231/1000000)⟩⟩, ⟨.polynomial 54, [27, 34], ⟨28, true, (111399/1000000)⟩⟩, ⟨.polynomial 35, [24, 60], ⟨59, true, (117233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [62, 15, 85, 88, 30, 24, 66], ⟨167, true, (5369/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 15, 86, 87, 22, 73, 3], ⟨156, true, (37277/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 5, 22, 88, 29, 75, 69], ⟨468, true, (49759/200000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (49759/200000)⟩, ⟨156, true, (37277/200000)⟩, ⟨167, true, (5369/40000)⟩, ⟨59, true, (117233/1000000)⟩, ⟨28, true, (111399/1000000)⟩, ⟨145, true, (297231/1000000)⟩, ⟨356, true, (403751/1000000)⟩, ⟨235, true, (484889/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 74, 40, 9, 30, 76, 70], ⟨478, true, (25777/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [50, 15, 37, 90, 87, 21, 38], ⟨169, true, (97647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 27, 87, 25, 95, 9, 86], ⟨236, true, (67299/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [60, 77, 84, 18, 13, 93], ⟨57, true, (125733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [61, 78, 85, 19, 8, 52, 63], ⟨78, false, (316541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [61, 77, 85, 2, 40, 21, 74], ⟨467, true, (13681/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 78, 86, 3, 34, 79, 74], ⟨569, true, (77129/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 26, 85, 4, 99, 38, 93], ⟨16, true, (59649/500000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (59649/500000)⟩, ⟨569, true, (77129/500000)⟩, ⟨467, true, (13681/125000)⟩, ⟨78, false, (316541/500000)⟩, ⟨57, true, (125733/1000000)⟩, ⟨236, true, (67299/500000)⟩, ⟨169, true, (97647/1000000)⟩, ⟨478, true, (25777/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [61, 10, 87, 88, 92, 30, 42], ⟨368, true, (97699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 30, 78, 80, 97, 32, 1], ⟨67, true, (1063/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [62, 31, 79, 81, 86, 57, 32], ⟨378, true, (9971/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [63, 32, 80, 82, 11, 36, 22], ⟨678, true, (193557/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [62, 0, 78, 79, 36, 4, 20], ⟨17, true, (148737/1000000)⟩⟩, ⟨.polynomial 40, [104, 3, 92], ⟨27, true, (2923/10000)⟩⟩, ⟨.polynomial 41, [103, 6, 86], ⟨13, true, (152649/500000)⟩⟩, ⟨.polynomial 57, [104, 5, 29], ⟨37, true, (417051/1000000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (417051/1000000)⟩, ⟨13, true, (152649/500000)⟩, ⟨27, true, (2923/10000)⟩, ⟨17, true, (148737/1000000)⟩, ⟨678, true, (193557/1000000)⟩, ⟨378, true, (9971/100000)⟩, ⟨67, true, (1063/10000)⟩, ⟨368, true, (97699/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨37, true, (417051/1000000)⟩, ⟨13, true, (152649/500000)⟩, ⟨27, true, (2923/10000)⟩, ⟨17, true, (148737/1000000)⟩, ⟨678, true, (193557/1000000)⟩, ⟨378, true, (9971/100000)⟩, ⟨67, true, (1063/10000)⟩, ⟨368, true, (97699/1000000)⟩, ⟨16, true, (59649/500000)⟩, ⟨569, true, (77129/500000)⟩, ⟨467, true, (13681/125000)⟩, ⟨78, false, (316541/500000)⟩, ⟨57, true, (125733/1000000)⟩, ⟨236, true, (67299/500000)⟩, ⟨169, true, (97647/1000000)⟩, ⟨478, true, (25777/200000)⟩, ⟨468, true, (49759/200000)⟩, ⟨156, true, (37277/200000)⟩, ⟨167, true, (5369/40000)⟩, ⟨59, true, (117233/1000000)⟩, ⟨356, true, (403751/1000000)⟩, ⟨235, true, (484889/1000000)⟩, ⟨168, true, (27087/250000)⟩, ⟨47, true, (133073/1000000)⟩, ⟨146, true, (193043/1000000)⟩, ⟨347, true, (64927/500000)⟩, ⟨247, true, (43119/250000)⟩, ⟨137, false, (9389/15625)⟩, ⟨358, true, (99549/1000000)⟩, ⟨38, true, (1536/15625)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨125, false, (410483423371/500000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨234, false, (10135445049/15625000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨15, false, (1027716867/1562500000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨34, false, (164341805483/200000000000)⟩, ⟨25, false, (13410505417/20000000000)⟩, ⟨24, false, (676474338361/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 27, 28, 29, 32, 51, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [23, 12, 50], ⟨45, true, (175903/500000)⟩⟩, ⟨.polynomial 43, [68, 65, 17], ⟨48, true, (86959/200000)⟩⟩, ⟨.polynomial 44, [10, 66, 24], ⟨18, true, (160323/500000)⟩⟩, ⟨.polynomial 45, [16, 62, 54], ⟨123, true, (160299/500000)⟩⟩, ⟨.polynomial 47, [65, 63, 21], ⟨125, true, (74477/200000)⟩⟩, ⟨.polynomial 48, [66, 62, 14], ⟨259, true, (170129/500000)⟩⟩, ⟨.polynomial 55, [65, 64, 24], ⟨127, true, (12809/40000)⟩⟩, ⟨.polynomial 49, [57, 17, 53], ⟨456, true, (36931/125000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (36931/125000)⟩, ⟨127, true, (12809/40000)⟩, ⟨259, true, (170129/500000)⟩, ⟨125, true, (74477/200000)⟩, ⟨123, true, (160299/500000)⟩, ⟨18, true, (160323/500000)⟩, ⟨48, true, (86959/200000)⟩, ⟨45, true, (175903/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [54, 53, 12], ⟨568, true, (379557/1000000)⟩⟩, ⟨.polynomial 2, [78, 74, 10, 28, 49], ⟨15, true, (120557/1000000)⟩⟩, ⟨.polynomial 51, [22, 74, 76, 16, 21], ⟨56, true, (67499/500000)⟩⟩, ⟨.polynomial 5, [7, 66, 74, 67, 48], ⟨138, true, (60449/500000)⟩⟩, ⟨.polynomial 9, [7, 65, 72, 66, 48], ⟨157, true, (111237/1000000)⟩⟩, ⟨.polynomial 10, [14, 60, 78, 67, 52], ⟨139, true, (117479/1000000)⟩⟩, ⟨.polynomial 56, [65, 8, 28, 35, 0, 75, 47], ⟨369, true, (54763/500000)⟩⟩, ⟨.polynomial 15, [71, 73, 63, 28, 40, 74, 42], ⟨246, true, (6091/50000)⟩⟩]
def state38 : List Endpoint := [⟨246, true, (6091/50000)⟩, ⟨369, true, (54763/500000)⟩, ⟨139, true, (117479/1000000)⟩, ⟨157, true, (111237/1000000)⟩, ⟨138, true, (60449/500000)⟩, ⟨56, true, (67499/500000)⟩, ⟨15, true, (120557/1000000)⟩, ⟨568, true, (379557/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [15, 23, 65, 84, 14, 36, 54], ⟨346, true, (249471/1000000)⟩⟩, ⟨.polynomial 58, [16, 22, 66, 17, 15, 70, 55], ⟨347, true, (6523/50000)⟩⟩, ⟨.polynomial 18, [39, 66, 71, 80, 78, 74, 49], ⟨237, true, (59787/200000)⟩⟩, ⟨.polynomial 19, [39, 67, 65, 75, 72, 43, 50], ⟨367, true, (218103/1000000)⟩⟩, ⟨.polynomial 20, [74, 87, 10, 3, 21, 12, 61], ⟨146, true, (9673/50000)⟩⟩, ⟨.polynomial 21, [11, 36, 18, 71, 87, 69, 51], ⟨47, true, (133217/1000000)⟩⟩, ⟨.polynomial 53, [50, 30, 88, 73, 51, 39, 63], ⟨168, true, (54177/500000)⟩⟩, ⟨.polynomial 23, [93, 12, 84], ⟨25, true, (160499/500000)⟩⟩]
def state39 : List Endpoint := [⟨25, true, (160499/500000)⟩, ⟨168, true, (54177/500000)⟩, ⟨47, true, (133217/1000000)⟩, ⟨146, true, (9673/50000)⟩, ⟨367, true, (218103/1000000)⟩, ⟨237, true, (59787/200000)⟩, ⟨347, true, (6523/50000)⟩, ⟨346, true, (249471/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [92, 30, 4], ⟨37, true, (417403/1000000)⟩⟩, ⟨.polynomial 29, [6, 85, 78], ⟨235, true, (96987/200000)⟩⟩, ⟨.polynomial 33, [79, 6, 72], ⟨356, true, (404103/1000000)⟩⟩, ⟨.polynomial 34, [77, 75, 14], ⟨145, true, (297237/1000000)⟩⟩, ⟨.polynomial 54, [30, 39], ⟨28, true, (11141/100000)⟩⟩, ⟨.polynomial 35, [23, 72], ⟨59, true, (23447/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [74, 14, 97, 100, 33, 23, 78], ⟨167, true, (5371/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 14, 98, 99, 21, 85, 3], ⟨156, true, (23299/125000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (23299/125000)⟩, ⟨167, true, (5371/40000)⟩, ⟨59, true, (23447/200000)⟩, ⟨28, true, (11141/100000)⟩, ⟨145, true, (297237/1000000)⟩, ⟨356, true, (404103/1000000)⟩, ⟨235, true, (96987/200000)⟩, ⟨37, true, (417403/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨156, true, (23299/125000)⟩, ⟨167, true, (5371/40000)⟩, ⟨59, true, (23447/200000)⟩, ⟨28, true, (11141/100000)⟩, ⟨356, true, (404103/1000000)⟩, ⟨235, true, (96987/200000)⟩, ⟨37, true, (417403/1000000)⟩, ⟨25, true, (160499/500000)⟩, ⟨168, true, (54177/500000)⟩, ⟨47, true, (133217/1000000)⟩, ⟨146, true, (9673/50000)⟩, ⟨367, true, (218103/1000000)⟩, ⟨237, true, (59787/200000)⟩, ⟨347, true, (6523/50000)⟩, ⟨369, true, (54763/500000)⟩, ⟨157, true, (111237/1000000)⟩, ⟨138, true, (60449/500000)⟩, ⟨56, true, (67499/500000)⟩, ⟨568, true, (379557/1000000)⟩, ⟨259, true, (170129/500000)⟩, ⟨48, true, (86959/200000)⟩, ⟨13, true, (152649/500000)⟩, ⟨378, true, (9971/100000)⟩, ⟨57, true, (125733/1000000)⟩, ⟨247, true, (43119/250000)⟩, ⟨358, true, (99549/1000000)⟩, ⟨38, true, (1536/15625)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨127, false, (171874389261749/251000000000000)⟩, ⟨239, false, (187683/250000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨39, false, (832240285841/1000000000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 23, 26, 30, 33, 37, 44, 58, 60, 61, 62, 63, 64, 66, 67, 68, 70, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 4, 17, 59, 20, 46, 40], ⟨468, true, (31371/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [36, 45, 24, 7, 21, 47, 41], ⟨478, true, (64677/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [35, 20, 57, 19, 65, 7, 56], ⟨236, true, (134603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [35, 47, 54, 15, 10, 63], ⟨57, true, (125737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [36, 48, 55, 16, 7, 30, 37], ⟨78, false, (633081/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [36, 47, 55, 2, 29, 18, 44], ⟨467, true, (54767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [37, 48, 56, 3, 25, 49, 44], ⟨569, true, (154259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [37, 21, 55, 4, 69, 28, 63], ⟨16, true, (119299/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (119299/1000000)⟩, ⟨569, true, (154259/1000000)⟩, ⟨467, true, (54767/500000)⟩, ⟨78, false, (633081/1000000)⟩, ⟨57, true, (125737/1000000)⟩, ⟨236, true, (134603/1000000)⟩, ⟨478, true, (64677/500000)⟩, ⟨468, true, (31371/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [37, 9, 57, 58, 62, 24, 30], ⟨368, true, (977/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 24, 48, 50, 67, 26, 1], ⟨67, true, (53153/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [38, 25, 49, 51, 56, 35, 26], ⟨378, true, (99711/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 26, 50, 52, 10, 29, 19], ⟨678, true, (97213/500000)⟩⟩, ⟨.polynomial 40, [73, 2, 61], ⟨27, true, (146153/500000)⟩⟩, ⟨.polynomial 41, [72, 5, 55], ⟨13, true, (305299/1000000)⟩⟩, ⟨.polynomial 57, [73, 4, 25], ⟨37, true, (417409/1000000)⟩⟩, ⟨.polynomial 42, [24, 11, 56], ⟨45, true, (175977/500000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (175977/500000)⟩, ⟨37, true, (417409/1000000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨27, true, (146153/500000)⟩, ⟨678, true, (97213/500000)⟩, ⟨378, true, (99711/1000000)⟩, ⟨67, true, (53153/500000)⟩, ⟨368, true, (977/10000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [74, 71, 15], ⟨48, true, (54621/125000)⟩⟩, ⟨.polynomial 44, [9, 72, 25], ⟨18, true, (320653/1000000)⟩⟩, ⟨.polynomial 47, [70, 68, 18], ⟨125, true, (46549/125000)⟩⟩, ⟨.polynomial 48, [71, 67, 12], ⟨259, true, (340259/1000000)⟩⟩, ⟨.polynomial 49, [61, 14, 57], ⟨456, true, (147767/500000)⟩⟩, ⟨.polynomial 50, [58, 57, 9], ⟨568, true, (190213/500000)⟩⟩, ⟨.polynomial 2, [82, 78, 8, 24, 56], ⟨15, true, (60279/500000)⟩⟩, ⟨.polynomial 51, [19, 78, 80, 13, 18], ⟨56, true, (67503/500000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (67503/500000)⟩, ⟨15, true, (60279/500000)⟩, ⟨568, true, (190213/500000)⟩, ⟨456, true, (147767/500000)⟩, ⟨259, true, (340259/1000000)⟩, ⟨125, true, (46549/125000)⟩, ⟨18, true, (320653/1000000)⟩, ⟨48, true, (54621/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 9, [5, 68, 75, 69, 56], ⟨157, true, (55619/500000)⟩⟩, ⟨.polynomial 52, [9, 16, 65, 84, 8, 29, 58], ⟨346, true, (50133/200000)⟩⟩, ⟨.polynomial 58, [10, 15, 66, 11, 9, 70, 59], ⟨347, true, (65373/500000)⟩⟩, ⟨.polynomial 18, [32, 66, 71, 80, 78, 74, 55], ⟨237, true, (4671/15625)⟩⟩, ⟨.polynomial 19, [32, 67, 65, 75, 72, 38, 56], ⟨367, true, (218253/1000000)⟩⟩, ⟨.polynomial 20, [74, 87, 6, 3, 15, 8, 64], ⟨146, true, (38731/200000)⟩⟩, ⟨.polynomial 21, [7, 28, 12, 71, 87, 69, 57], ⟨47, true, (66643/500000)⟩⟩, ⟨.polynomial 53, [56, 23, 88, 73, 57, 31, 66], ⟨168, true, (21671/200000)⟩⟩]
def state44 : List Endpoint := [⟨168, true, (21671/200000)⟩, ⟨47, true, (66643/500000)⟩, ⟨146, true, (38731/200000)⟩, ⟨367, true, (218253/1000000)⟩, ⟨237, true, (4671/15625)⟩, ⟨347, true, (65373/500000)⟩, ⟨346, true, (50133/200000)⟩, ⟨157, true, (55619/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨168, true, (21671/200000)⟩, ⟨47, true, (66643/500000)⟩, ⟨146, true, (38731/200000)⟩, ⟨367, true, (218253/1000000)⟩, ⟨237, true, (4671/15625)⟩, ⟨347, true, (65373/500000)⟩, ⟨157, true, (55619/500000)⟩, ⟨56, true, (67503/500000)⟩, ⟨15, true, (60279/500000)⟩, ⟨568, true, (190213/500000)⟩, ⟨259, true, (340259/1000000)⟩, ⟨48, true, (54621/125000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨27, true, (146153/500000)⟩, ⟨378, true, (99711/1000000)⟩, ⟨67, true, (53153/500000)⟩, ⟨368, true, (977/10000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨78, false, (633081/1000000)⟩, ⟨57, true, (125737/1000000)⟩, ⟨247, true, (43119/250000)⟩, ⟨38, true, (1536/15625)⟩, ⟨158, false, (82496913051/100000000000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨235, false, (187683/250000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (526788970011/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 18, 19, 21, 22, 23, 24, 27, 28, 56, 58, 59, 60, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [51, 7, 42], ⟨25, true, (160503/500000)⟩⟩, ⟨.polynomial 25, [50, 16, 4], ⟨37, true, (417559/1000000)⟩⟩, ⟨.polynomial 28, [19, 47, 2], ⟨18, true, (160327/500000)⟩⟩, ⟨.polynomial 29, [7, 44, 38], ⟨235, true, (30309/62500)⟩⟩, ⟨.polynomial 33, [39, 7, 32], ⟨356, true, (404253/1000000)⟩⟩, ⟨.polynomial 34, [37, 35, 11], ⟨145, true, (148619/500000)⟩⟩, ⟨.polynomial 54, [19, 24], ⟨28, true, (111413/1000000)⟩⟩, ⟨.polynomial 59, [1], ⟨134, false, (351381/500000)⟩⟩]
def state45 : List Endpoint := [⟨134, false, (351381/500000)⟩, ⟨28, true, (111413/1000000)⟩, ⟨145, true, (148619/500000)⟩, ⟨356, true, (404253/1000000)⟩, ⟨235, true, (30309/62500)⟩, ⟨18, true, (160327/500000)⟩, ⟨37, true, (417559/1000000)⟩, ⟨25, true, (160503/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 3, 15, 57, 19, 45, 39], ⟨468, true, (252031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [36, 44, 28, 7, 20, 46, 40], ⟨478, true, (25917/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 19, 55, 17, 63, 6, 54], ⟨236, true, (33651/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [36, 46, 52, 15, 10, 61], ⟨57, true, (62869/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [37, 47, 53, 16, 5, 33, 38], ⟨78, false, (15827/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [37, 46, 53, 2, 33, 18, 43], ⟨467, true, (54787/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [38, 47, 54, 3, 24, 48, 43], ⟨569, true, (7713/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 21, 45, 47, 63, 22, 32], ⟨67, true, (106307/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (106307/1000000)⟩, ⟨569, true, (7713/50000)⟩, ⟨467, true, (54787/500000)⟩, ⟨78, false, (15827/25000)⟩, ⟨57, true, (62869/500000)⟩, ⟨236, true, (33651/250000)⟩, ⟨478, true, (25917/200000)⟩, ⟨468, true, (252031/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [65, 0, 19], ⟨37, true, (10439/25000)⟩⟩, ⟨.polynomial 42, [18, 5, 49], ⟨45, true, (44003/125000)⟩⟩, ⟨.polynomial 43, [66, 63, 9], ⟨48, true, (438031/1000000)⟩⟩, ⟨.polynomial 48, [61, 58, 4], ⟨259, true, (17013/50000)⟩⟩, ⟨.polynomial 49, [52, 6, 48], ⟨456, true, (147787/500000)⟩⟩, ⟨.polynomial 51, [9, 66, 68, 5, 8], ⟨56, true, (135007/1000000)⟩⟩, ⟨.polynomial 52, [4, 38, 53, 71, 3, 17, 48], ⟨346, true, (125619/500000)⟩⟩, ⟨.polynomial 58, [5, 37, 54, 6, 4, 58, 49], ⟨347, true, (130883/1000000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (130883/1000000)⟩, ⟨346, true, (125619/500000)⟩, ⟨56, true, (135007/1000000)⟩, ⟨456, true, (147787/500000)⟩, ⟨259, true, (17013/50000)⟩, ⟨48, true, (438031/1000000)⟩, ⟨45, true, (44003/125000)⟩, ⟨37, true, (10439/25000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [20, 54, 59, 67, 65, 62, 47], ⟨237, true, (149473/500000)⟩⟩, ⟨.polynomial 19, [20, 55, 53, 63, 60, 27, 48], ⟨367, true, (2729/12500)⟩⟩, ⟨.polynomial 20, [62, 74, 34, 3, 38, 5, 53], ⟨146, true, (48437/250000)⟩⟩, ⟨.polynomial 21, [35, 17, 24, 59, 74, 57, 49], ⟨47, true, (3333/25000)⟩⟩, ⟨.polynomial 26, [0, 16, 60], ⟨45, true, (176029/500000)⟩⟩, ⟨.polynomial 29, [4, 70, 64], ⟨235, true, (242473/500000)⟩⟩, ⟨.polynomial 33, [65, 4, 58], ⟨356, true, (2527/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 0, 9, 80, 12, 68, 62], ⟨468, true, (252549/1000000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (252549/1000000)⟩, ⟨356, true, (2527/6250)⟩, ⟨235, true, (242473/500000)⟩, ⟨45, true, (176029/500000)⟩, ⟨47, true, (3333/25000)⟩, ⟨146, true, (48437/250000)⟩, ⟨367, true, (2729/12500)⟩, ⟨237, true, (149473/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨468, true, (252549/1000000)⟩, ⟨356, true, (2527/6250)⟩, ⟨235, true, (242473/500000)⟩, ⟨45, true, (176029/500000)⟩, ⟨146, true, (48437/250000)⟩, ⟨347, true, (130883/1000000)⟩, ⟨56, true, (135007/1000000)⟩, ⟨259, true, (17013/50000)⟩, ⟨78, false, (15827/25000)⟩, ⟨57, true, (62869/500000)⟩, ⟨236, true, (33651/250000)⟩, ⟨134, false, (351381/500000)⟩, ⟨157, true, (55619/500000)⟩, ⟨15, true, (60279/500000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨368, true, (977/10000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨247, true, (43119/250000)⟩, ⟨145, false, (95467739567/200000000000)⟩, ⟨123, false, (164434519107/250000000000)⟩, ⟨58, false, (876127/1000000)⟩, ⟨35, false, (174871/200000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (131392505429/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (104532260433/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 8, 10, 12, 19, 20, 21, 24, 38, 40, 44, 48, 49, 52, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 84, 85] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [19, 27, 33, 10, 17, 5, 24], ⟨467, true, (109593/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 13, 25, 27, 40, 7, 17], ⟨67, true, (26577/250000)⟩⟩, ⟨.polynomial 43, [41, 38, 2], ⟨48, true, (438549/1000000)⟩⟩, ⟨.polynomial 49, [29, 2, 25], ⟨456, true, (295593/1000000)⟩⟩, ⟨.polynomial 51, [13, 40, 42, 2, 12], ⟨56, true, (4219/31250)⟩⟩, ⟨.polynomial 52, [8, 20, 30, 45, 2, 6, 25], ⟨346, true, (50303/200000)⟩⟩, ⟨.polynomial 19, [7, 30, 28, 37, 34, 10, 24], ⟨367, true, (218351/1000000)⟩⟩, ⟨.polynomial 20, [36, 46, 20, 1, 21, 3, 28], ⟨146, true, (193793/1000000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (193793/1000000)⟩, ⟨367, true, (218351/1000000)⟩, ⟨346, true, (50303/200000)⟩, ⟨56, true, (4219/31250)⟩, ⟨456, true, (295593/1000000)⟩, ⟨48, true, (438549/1000000)⟩, ⟨67, true, (26577/250000)⟩, ⟨467, true, (109593/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [36, 1, 30], ⟨356, true, (404351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [30, 0, 4, 49, 6, 39, 34], ⟨468, true, (252801/1000000)⟩⟩, ⟨.polynomial 43, [49, 46, 0], ⟨48, true, (438801/1000000)⟩⟩, ⟨.polynomial 19, [2, 35, 33, 42, 39, 3, 29], ⟨367, true, (109183/500000)⟩⟩, ⟨.polynomial 33, [40, 0, 34], ⟨356, true, (202183/500000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (202183/500000)⟩, ⟨367, true, (109183/500000)⟩, ⟨48, true, (438801/1000000)⟩, ⟨468, true, (252801/1000000)⟩, ⟨356, true, (404351/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305299/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-438801/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-242473/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-17013/50000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((351381/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-202183/500000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (305299/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((305299/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (438801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((438801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (242473/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((242473/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (17013/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((17013/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (351381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((351381/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (202183/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((202183/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((63179/500000),(518963/1000000)), ((124451/1000000),(75129/200000)), ((39/64),(215101/250000)), ((564371/1000000),(396281/500000)), ((564371/1000000),(215101/250000)), ((564371/1000000),(436819/500000)), ((217429/1000000),(456153/1000000)), ((219313/1000000),(68137/125000)), ((505577/1000000),(191893/250000)), ((656531/1000000),(220/251)), ((157791/200000),1), ((63179/500000),(88467/250000)), ((124451/1000000),(520331/1000000)), ((73397/100000),1)]

def box0 : Box := [((123873/1000000),(526959/1000000)), ((123623/1000000),(389409/1000000)), ((608569/1000000),(174871/200000)), ((281337/500000),(813217/1000000)), ((260729/500000),(174871/200000)), ((106207/200000),(876129/1000000)), ((216623/1000000),(8286/15625)), ((216873/1000000),(552727/1000000)), ((116909/250000),(195347/250000)), ((19267/31250),(220/251)), ((386159/500000),1), ((123873/1000000),(425247/1000000)), ((123623/1000000),(106819/200000)), ((703677/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(526959/1000000)⟩, ⟨1,3,true,(281337/500000)⟩, ⟨1,11,false,(425247/1000000)⟩, ⟨2,1,false,(389409/1000000)⟩, ⟨2,2,true,(608569/1000000)⟩, ⟨3,12,false,(106819/200000)⟩, ⟨4,10,true,(386159/500000)⟩, ⟨5,3,false,(813217/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123873/1000000),(526959/1000000)), ((123623/1000000),(389409/1000000)), ((608569/1000000),(174871/200000)), ((281337/500000),(813217/1000000)), ((260729/500000),(174871/200000)), ((281337/500000),(876129/1000000)), ((216623/1000000),(469989/1000000)), ((216873/1000000),(552703/1000000)), ((470777/1000000),(156271/200000)), ((638843/1000000),(220/251)), ((386159/500000),1), ((123873/1000000),(425247/1000000)), ((123623/1000000),(106819/200000)), ((87963/125000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(87963/125000)⟩, ⟨7,7,false,(552703/1000000)⟩, ⟨8,8,true,(234023/500000)⟩, ⟨9,9,true,(638843/1000000)⟩, ⟨10,8,false,(156271/200000)⟩, ⟨11,6,false,(469989/1000000)⟩, ⟨12,8,true,(470777/1000000)⟩, ⟨13,5,true,(281337/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125471/1000000),(526959/1000000)), ((30971/250000),(389409/1000000)), ((608569/1000000),(86509/100000)), ((281337/500000),(813217/1000000)), ((281337/500000),(86509/100000)), ((281337/500000),(874573/1000000)), ((216623/1000000),(469989/1000000)), ((216873/1000000),(54769/100000)), ((470777/1000000),(156271/200000)), ((638843/1000000),(220/251)), ((386159/500000),1), ((123873/1000000),(425247/1000000)), ((30971/250000),(106819/200000)), ((87963/125000),1)]
def cutGroup2 : List Cut := [⟨14,2,false,(86509/100000)⟩, ⟨15,4,false,(86509/100000)⟩, ⟨16,5,false,(874573/1000000)⟩, ⟨17,12,true,(30971/250000)⟩, ⟨18,1,true,(30971/250000)⟩, ⟨19,4,true,(281337/500000)⟩, ⟨20,7,false,(54769/100000)⟩, ⟨21,0,true,(125471/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125471/1000000),(521663/1000000)), ((31037/250000),(23759/62500)), ((304547/500000),(86509/100000)), ((281337/500000),(813217/1000000)), ((281337/500000),(86509/100000)), ((281337/500000),(874573/1000000)), ((216623/1000000),(469989/1000000)), ((216873/1000000),(54769/100000)), ((470777/1000000),(156271/200000)), ((638843/1000000),(220/251)), ((386159/500000),1), ((25103/200000),(23401/62500)), ((31037/250000),(52483/100000)), ((87963/125000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(31037/250000)⟩, ⟨0,0,false,(521663/1000000)⟩, ⟨1,11,false,(23401/62500)⟩, ⟨23,12,true,(31037/250000)⟩, ⟨24,11,true,(25103/200000)⟩, ⟨2,1,false,(23759/62500)⟩, ⟨2,2,true,(304547/500000)⟩, ⟨3,12,false,(52483/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125471/1000000),(521663/1000000)), ((31037/250000),(23759/62500)), ((304547/500000),(13512/15625)), ((281337/500000),(792669/1000000)), ((281337/500000),(86509/100000)), ((281337/500000),(174897/200000)), ((216623/1000000),(469989/1000000)), ((2731/12500),(54769/100000)), ((491973/1000000),(156271/200000)), ((327837/500000),(220/251)), ((195947/250000),1), ((25103/200000),(23401/62500)), ((31037/250000),(52483/100000)), ((732937/1000000),1)]
def cutGroup4 : List Cut := [⟨4,2,false,(13512/15625)⟩, ⟨4,10,true,(195947/250000)⟩, ⟨5,3,false,(792669/1000000)⟩, ⟨6,5,false,(174897/200000)⟩, ⟨6,13,true,(732937/1000000)⟩, ⟨8,8,true,(491973/1000000)⟩, ⟨9,9,true,(327837/500000)⟩, ⟨25,7,true,(2731/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12557/100000),(521663/1000000)), ((31037/250000),(23759/62500)), ((304547/500000),(860591/1000000)), ((281337/500000),(792669/1000000)), ((281337/500000),(13512/15625)), ((281337/500000),(174897/200000)), ((54287/250000),(460579/1000000)), ((2731/12500),(54769/100000)), ((252339/500000),(772051/1000000)), ((327837/500000),(220/251)), ((195947/250000),1), ((12557/100000),(23401/62500)), ((31037/250000),(52483/100000)), ((732937/1000000),1)]
def cutGroup5 : List Cut := [⟨26,6,true,(54287/250000)⟩, ⟨10,8,false,(772051/1000000)⟩, ⟨11,6,false,(460579/1000000)⟩, ⟨12,8,true,(252339/500000)⟩, ⟨27,4,false,(13512/15625)⟩, ⟨28,0,true,(12557/100000)⟩, ⟨29,11,true,(12557/100000)⟩, ⟨14,2,false,(860591/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126309/1000000),(518963/1000000)), ((124429/1000000),(23759/62500)), ((304547/500000),(860591/1000000)), ((281337/500000),(792669/1000000)), ((281337/500000),(860591/1000000)), ((281337/500000),(436859/500000)), ((54287/250000),(460579/1000000)), ((2731/12500),(546813/1000000)), ((252339/500000),(772051/1000000)), ((327837/500000),(220/251)), ((195947/250000),1), ((12557/100000),(23401/62500)), ((62153/500000),(52483/100000)), ((732937/1000000),1)]
def cutGroup6 : List Cut := [⟨15,4,false,(860591/1000000)⟩, ⟨16,5,false,(436859/500000)⟩, ⟨17,12,true,(62153/500000)⟩, ⟨18,1,true,(62153/500000)⟩, ⟨20,7,false,(546813/1000000)⟩, ⟨21,0,true,(126309/1000000)⟩, ⟨22,1,true,(124429/1000000)⟩, ⟨0,0,false,(518963/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126309/1000000),(518963/1000000)), ((124429/1000000),(75129/200000)), ((39/64),(53777/62500)), ((564371/1000000),(792669/1000000)), ((281337/500000),(860591/1000000)), ((281337/500000),(436859/500000)), ((54287/250000),(460579/1000000)), ((2731/12500),(546813/1000000)), ((252339/500000),(772051/1000000)), ((327837/500000),(220/251)), ((195947/250000),1), ((12633/100000),(88467/250000)), ((124429/1000000),(520331/1000000)), ((732937/1000000),1)]
def cutGroup7 : List Cut := [⟨1,3,true,(564371/1000000)⟩, ⟨1,11,false,(88467/250000)⟩, ⟨23,12,true,(124429/1000000)⟩, ⟨24,11,true,(12633/100000)⟩, ⟨2,1,false,(75129/200000)⟩, ⟨2,2,true,(39/64)⟩, ⟨3,12,false,(520331/1000000)⟩, ⟨4,2,false,(53777/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126309/1000000),(518963/1000000)), ((124429/1000000),(75129/200000)), ((39/64),(53777/62500)), ((564371/1000000),(396281/500000)), ((281337/500000),(860591/1000000)), ((281337/500000),(87367/100000)), ((54287/250000),(460579/1000000)), ((219313/1000000),(68137/125000)), ((505577/1000000),(772051/1000000)), ((656531/1000000),(220/251)), ((157791/200000),1), ((12633/100000),(88467/250000)), ((124429/1000000),(520331/1000000)), ((73397/100000),1)]
def cutGroup8 : List Cut := [⟨4,10,true,(157791/200000)⟩, ⟨5,3,false,(396281/500000)⟩, ⟨6,5,false,(87367/100000)⟩, ⟨6,13,true,(73397/100000)⟩, ⟨7,7,false,(68137/125000)⟩, ⟨8,8,true,(505577/1000000)⟩, ⟨9,9,true,(656531/1000000)⟩, ⟨25,7,true,(219313/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63179/500000),(518963/1000000)), ((124429/1000000),(75129/200000)), ((39/64),(215101/250000)), ((564371/1000000),(396281/500000)), ((281337/500000),(53777/62500)), ((564371/1000000),(87367/100000)), ((217429/1000000),(456153/1000000)), ((219313/1000000),(68137/125000)), ((505577/1000000),(191893/250000)), ((656531/1000000),(220/251)), ((157791/200000),1), ((63179/500000),(88467/250000)), ((124429/1000000),(520331/1000000)), ((73397/100000),1)]
def cutGroup9 : List Cut := [⟨26,6,true,(217429/1000000)⟩, ⟨10,8,false,(191893/250000)⟩, ⟨11,6,false,(456153/1000000)⟩, ⟨13,5,true,(564371/1000000)⟩, ⟨27,4,false,(53777/62500)⟩, ⟨28,0,true,(63179/500000)⟩, ⟨29,11,true,(63179/500000)⟩, ⟨14,2,false,(215101/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨15,4,false,(215101/250000)⟩, ⟨16,5,false,(436819/500000)⟩, ⟨17,12,true,(124451/1000000)⟩, ⟨18,1,true,(124451/1000000)⟩, ⟨19,4,true,(564371/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  exact coordinate_bounds p hbox hs hstate50


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmpmpmppp
