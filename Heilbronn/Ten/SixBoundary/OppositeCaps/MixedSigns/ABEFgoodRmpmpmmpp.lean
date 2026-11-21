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

/-! The scalar contradiction of the AB/EF route Rmpmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmpp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,1,9) false (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((143004649/251000000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 true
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (5214749611101/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5214749611101/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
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
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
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
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 2 5 1 8
def clause : Clause := [[(-1,[125, 478]), (1,[158, 247]), (-1,[128, 457]), (-1,[258, 147])]]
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
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 63, 72, 66, 16], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [71, 62, 70, 68, 16], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [80, 52, 76, 61, 22], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [57, 49, 56, 52, 8], ⟨246, true, (113147/1000000)⟩⟩, ⟨.polynomial 4, [82, 42, 77, 60, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [63, 48, 61, 49, 18], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 6, [83, 45, 79, 58, 18], ⟨57, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [80, 34, 6, 44, 11], ⟨59, true, (53977/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (53977/500000)⟩, ⟨57, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨246, true, (113147/1000000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 44, 57, 52, 19], ⟨146, true, (64219/500000)⟩⟩, ⟨.polynomial 9, [67, 36, 57, 50, 15], ⟨139, true, (3551/20000)⟩⟩, ⟨.polynomial 10, [64, 37, 58, 43, 16], ⟨149, true, (9143/62500)⟩⟩, ⟨.polynomial 11, [6, 41, 78, 54, 26], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [9, 39, 60, 49, 14], ⟨259, true, (129707/1000000)⟩⟩, ⟨.polynomial 13, [38, 91, 59, 86, 0, 84, 29], ⟨256, true, (101573/1000000)⟩⟩, ⟨.polynomial 14, [50, 81, 49, 13, 8, 12, 31], ⟨168, true, (24729/250000)⟩⟩, ⟨.polynomial 15, [60, 76, 47, 10, 55, 83, 29], ⟨346, true, (66427/500000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (66427/500000)⟩, ⟨168, true, (24729/250000)⟩, ⟨256, true, (101573/1000000)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (9143/62500)⟩, ⟨139, true, (3551/20000)⟩, ⟨146, true, (64219/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 67, 77, 71, 84, 2, 36], ⟨468, true, (116279/1000000)⟩⟩, ⟨.polynomial 17, [90, 63, 54, 92, 9, 74, 33], ⟨256, true, (29943/250000)⟩⟩, ⟨.polynomial 18, [77, 47, 57, 72, 70, 62, 19], ⟨237, true, (98399/500000)⟩⟩, ⟨.polynomial 19, [59, 48, 45, 63, 58, 10, 20], ⟨367, true, (69831/500000)⟩⟩, ⟨.polynomial 20, [19, 48, 84, 51, 87, 49, 20], ⟨47, true, (3041/25000)⟩⟩, ⟨.polynomial 21, [75, 44, 10, 73, 69, 52, 28], ⟨157, true, (3817/40000)⟩⟩, ⟨.polynomial 22, [63, 84, 21, 2, 94, 48, 39], ⟨167, true, (93193/1000000)⟩⟩, ⟨.polynomial 23, [98, 21, 5], ⟨25, true, (66589/200000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (66589/200000)⟩, ⟨167, true, (93193/1000000)⟩, ⟨157, true, (3817/40000)⟩, ⟨47, true, (3041/25000)⟩, ⟨367, true, (69831/500000)⟩, ⟨237, true, (98399/500000)⟩, ⟨256, true, (29943/250000)⟩, ⟨468, true, (116279/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 93, 8], ⟨34, true, (159427/500000)⟩⟩, ⟨.polynomial 25, [42, 18, 64], ⟨37, false, (331661/500000)⟩⟩, ⟨.polynomial 26, [97, 88, 6], ⟨37, true, (162831/500000)⟩⟩, ⟨.polynomial 27, [6, 20, 58], ⟨45, true, (334813/1000000)⟩⟩, ⟨.polynomial 28, [97, 89, 11], ⟨48, true, (302279/1000000)⟩⟩, ⟨.polynomial 29, [94, 90, 14], ⟨18, true, (71229/250000)⟩⟩, ⟨.polynomial 30, [11, 82, 69], ⟨235, true, (191399/500000)⟩⟩, ⟨.polynomial 31, [80, 78, 8], ⟨127, true, (279193/1000000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (279193/1000000)⟩, ⟨235, true, (191399/500000)⟩, ⟨18, true, (71229/250000)⟩, ⟨48, true, (302279/1000000)⟩, ⟨45, true, (334813/1000000)⟩, ⟨37, true, (162831/500000)⟩, ⟨37, false, (331661/500000)⟩, ⟨34, true, (159427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨127, true, (279193/1000000)⟩, ⟨235, true, (191399/500000)⟩, ⟨18, true, (71229/250000)⟩, ⟨48, true, (302279/1000000)⟩, ⟨45, true, (334813/1000000)⟩, ⟨37, true, (162831/500000)⟩, ⟨37, false, (331661/500000)⟩, ⟨34, true, (159427/500000)⟩, ⟨25, true, (66589/200000)⟩, ⟨157, true, (3817/40000)⟩, ⟨47, true, (3041/25000)⟩, ⟨237, true, (98399/500000)⟩, ⟨256, true, (29943/250000)⟩, ⟨168, true, (24729/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (9143/62500)⟩, ⟨139, true, (3551/20000)⟩, ⟨59, true, (53977/500000)⟩, ⟨57, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨246, true, (113147/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 17, 20, 21, 22, 24, 25, 26, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 61, 62, 63, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 84, 86, 88, 92, 93, 95, 97, 99, 101, 103, 104, 105, 107, 108, 110] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [49, 47, 9], ⟨145, true, (11257/40000)⟩⟩, ⟨.polynomial 33, [73, 7], ⟨17, true, (49047/500000)⟩⟩, ⟨.polynomial 34, [3, 32], ⟨234, true, (24921/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [45, 23, 73, 77, 1, 3, 50], ⟨167, true, (11893/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [45, 16, 25, 78, 71, 64, 50], ⟨169, true, (62697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [45, 64, 70, 79, 12, 2, 60], ⟨346, true, (21529/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [46, 65, 71, 80, 79, 7, 58], ⟨356, true, (365983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [47, 66, 72, 81, 25, 69, 51], ⟨567, true, (19511/200000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (19511/200000)⟩, ⟨356, true, (365983/1000000)⟩, ⟨346, true, (21529/125000)⟩, ⟨169, true, (62697/500000)⟩, ⟨167, true, (11893/100000)⟩, ⟨234, true, (24921/200000)⟩, ⟨17, true, (49047/500000)⟩, ⟨145, true, (11257/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 2, 78, 79, 30, 62, 7], ⟨156, true, (2558/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 2, 30, 80, 12, 65, 57], ⟨468, true, (36077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [48, 3, 31, 81, 79, 24], ⟨568, true, (303179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 64, 29, 16, 14, 67, 59], ⟨478, true, (23041/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [48, 2, 78, 82, 16, 81], ⟨56, true, (63533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [49, 3, 79, 83, 48, 61], ⟨568, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [49, 3, 80, 1, 90, 15, 78], ⟨236, true, (30937/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [48, 68, 77, 26, 58, 56], ⟨27, false, (57147/100000)⟩⟩]
def state5 : List Endpoint := [⟨27, false, (57147/100000)⟩, ⟨236, true, (30937/250000)⟩, ⟨568, false, (1297/2000)⟩, ⟨56, true, (63533/500000)⟩, ⟨478, true, (23041/200000)⟩, ⟨568, true, (303179/1000000)⟩, ⟨468, true, (36077/200000)⟩, ⟨156, true, (2558/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [49, 69, 78, 27, 24, 89], ⟨57, true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [50, 70, 79, 28, 77, 33, 63], ⟨179, true, (25283/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [46, 9, 79, 30, 82, 32, 37], ⟨368, true, (94669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [44, 63, 69, 72, 4, 31, 78], ⟨267, true, (12513/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 29, 67, 69, 27, 93, 92], ⟨37, true, (354363/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 30, 68, 70, 91, 8, 89], ⟨67, true, (98631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 31, 69, 71, 25, 91, 24], ⟨78, true, (177743/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 32, 70, 72, 13, 12, 36], ⟨678, true, (146501/1000000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (146501/1000000)⟩, ⟨78, true, (177743/500000)⟩, ⟨67, true, (98631/1000000)⟩, ⟨37, true, (354363/1000000)⟩, ⟨267, true, (12513/125000)⟩, ⟨368, true, (94669/1000000)⟩, ⟨179, true, (25283/200000)⟩, ⟨57, true, (25367/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [10, 0, 69, 16, 46, 92, 26], ⟨17, true, (3913/31250)⟩⟩, ⟨.polynomial 35, [88, 52], ⟨249, true, (66193/250000)⟩⟩, ⟨.polynomial 36, [100, 13, 38], ⟨25, true, (169919/500000)⟩⟩, ⟨.polynomial 37, [37, 10, 76], ⟨45, true, (13659/40000)⟩⟩, ⟨.polynomial 38, [98, 94, 18], ⟨48, true, (73277/200000)⟩⟩, ⟨.polynomial 39, [14, 90, 80], ⟨123, true, (77437/250000)⟩⟩, ⟨.polynomial 40, [91, 10, 26], ⟨127, true, (156017/500000)⟩⟩, ⟨.polynomial 41, [92, 90, 26], ⟨129, true, (155697/500000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (155697/500000)⟩, ⟨127, true, (156017/500000)⟩, ⟨123, true, (77437/250000)⟩, ⟨48, true, (73277/200000)⟩, ⟨45, true, (13659/40000)⟩, ⟨25, true, (169919/500000)⟩, ⟨249, true, (66193/250000)⟩, ⟨17, true, (3913/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨129, true, (155697/500000)⟩, ⟨127, true, (156017/500000)⟩, ⟨123, true, (77437/250000)⟩, ⟨48, true, (73277/200000)⟩, ⟨45, true, (13659/40000)⟩, ⟨25, true, (169919/500000)⟩, ⟨249, true, (66193/250000)⟩, ⟨17, true, (3913/31250)⟩, ⟨678, true, (146501/1000000)⟩, ⟨78, true, (177743/500000)⟩, ⟨67, true, (98631/1000000)⟩, ⟨37, true, (354363/1000000)⟩, ⟨267, true, (12513/125000)⟩, ⟨368, true, (94669/1000000)⟩, ⟨179, true, (25283/200000)⟩, ⟨27, false, (57147/100000)⟩, ⟨236, true, (30937/250000)⟩, ⟨478, true, (23041/200000)⟩, ⟨156, true, (2558/15625)⟩, ⟨567, true, (19511/200000)⟩, ⟨356, true, (365983/1000000)⟩, ⟨145, true, (11257/40000)⟩, ⟨235, true, (191399/500000)⟩, ⟨18, true, (71229/250000)⟩, ⟨47, true, (3041/25000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (9143/62500)⟩, ⟨59, true, (53977/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 23, 24, 25, 31, 33, 34, 42, 46, 47, 49, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [19, 46, 8], ⟨568, true, (10533/31250)⟩⟩, ⟨.polynomial 0, [72, 66, 71, 28, 42], ⟨15, true, (112781/1000000)⟩⟩, ⟨.polynomial 1, [6, 66, 70, 69, 42], ⟨56, true, (127889/1000000)⟩⟩, ⟨.polynomial 3, [64, 61, 9, 62, 35], ⟨246, true, (60301/500000)⟩⟩, ⟨.polynomial 4, [78, 29, 75, 66, 41], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 5, [7, 60, 67, 61, 43], ⟨138, true, (26321/250000)⟩⟩, ⟨.polynomial 6, [11, 60, 77, 66, 43], ⟨57, true, (127687/1000000)⟩⟩, ⟨.polynomial 7, [78, 54, 5, 60, 38], ⟨59, true, (3423/31250)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (3423/31250)⟩, ⟨57, true, (127687/1000000)⟩, ⟨138, true, (26321/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨246, true, (60301/500000)⟩, ⟨56, true, (127889/1000000)⟩, ⟨15, true, (112781/1000000)⟩, ⟨568, true, (10533/31250)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [10, 34, 8, 64, 42], ⟨139, true, (207099/1000000)⟩⟩, ⟨.polynomial 10, [70, 56, 9, 30, 42], ⟨149, true, (158037/1000000)⟩⟩, ⟨.polynomial 11, [5, 59, 77, 65, 50], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 17, [82, 69, 64, 83, 3, 27, 52], ⟨256, true, (3099/25000)⟩⟩, ⟨.polynomial 44, [73, 66, 60, 34, 13, 69, 43], ⟨247, true, (26977/200000)⟩⟩, ⟨.polynomial 45, [17, 26, 62, 82, 16, 33, 52], ⟨346, true, (39947/200000)⟩⟩, ⟨.polynomial 18, [36, 62, 68, 75, 74, 70, 43], ⟨237, true, (53489/250000)⟩⟩, ⟨.polynomial 46, [86, 32, 4, 39, 10, 65, 54], ⟨347, true, (28791/250000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (28791/250000)⟩, ⟨237, true, (53489/250000)⟩, ⟨346, true, (39947/200000)⟩, ⟨247, true, (26977/200000)⟩, ⟨256, true, (3099/25000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (158037/1000000)⟩, ⟨139, true, (207099/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [14, 33, 39, 66, 83, 64, 44], ⟨47, true, (15737/125000)⟩⟩, ⟨.polynomial 47, [19, 62, 8, 77, 17, 71, 52], ⟨157, true, (51147/500000)⟩⟩, ⟨.polynomial 48, [7, 84, 85, 70, 13, 36, 60], ⟨168, true, (25569/250000)⟩⟩, ⟨.polynomial 23, [91, 16, 7], ⟨25, true, (344849/1000000)⟩⟩, ⟨.polynomial 24, [89, 88, 6], ⟨34, true, (77147/200000)⟩⟩, ⟨.polynomial 27, [4, 14, 71], ⟨45, true, (346583/1000000)⟩⟩, ⟨.polynomial 29, [88, 86, 3], ⟨18, true, (72069/250000)⟩⟩, ⟨.polynomial 30, [8, 83, 77], ⟨235, true, (99989/250000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (99989/250000)⟩, ⟨18, true, (72069/250000)⟩, ⟨45, true, (346583/1000000)⟩, ⟨34, true, (77147/200000)⟩, ⟨25, true, (344849/1000000)⟩, ⟨168, true, (25569/250000)⟩, ⟨157, true, (51147/500000)⟩, ⟨47, true, (15737/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 49, [11, 84, 74], ⟨245, true, (64177/200000)⟩⟩, ⟨.polynomial 50, [13, 84, 43], ⟨125, true, (5948/15625)⟩⟩, ⟨.polynomial 32, [76, 74, 8], ⟨145, true, (144147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [71, 23, 95, 99, 25, 1, 0], ⟨156, true, (2696/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [72, 24, 96, 100, 35, 29, 76], ⟨167, true, (16019/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [44, 41, 39, 101, 94, 29, 43], ⟨169, true, (13613/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 88, 93, 102, 101, 6, 83], ⟨356, true, (18443/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 89, 94, 103, 24, 91, 76], ⟨567, true, (19763/200000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (19763/200000)⟩, ⟨356, true, (18443/50000)⟩, ⟨169, true, (13613/100000)⟩, ⟨167, true, (16019/125000)⟩, ⟨156, true, (2696/15625)⟩, ⟨145, true, (144147/500000)⟩, ⟨125, true, (5948/15625)⟩, ⟨245, true, (64177/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 1, 29, 101, 35, 87, 81], ⟨468, true, (4161/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 87, 26, 44, 36, 88, 82], ⟨478, true, (122007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [74, 1, 98, 102, 12, 101], ⟨56, true, (3213/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 34, 99, 0, 109, 11, 97], ⟨236, true, (125569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 82, 45, 29, 110, 12, 98], ⟨237, true, (108747/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [74, 91, 97, 0, 17, 108], ⟨57, true, (64153/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [75, 92, 98, 1, 38, 29, 85], ⟨179, true, (26813/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [75, 91, 98, 3, 26, 23, 87], ⟨467, true, (4081/40000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (4081/40000)⟩, ⟨179, true, (26813/200000)⟩, ⟨57, true, (64153/500000)⟩, ⟨237, true, (108747/500000)⟩, ⟨236, true, (125569/1000000)⟩, ⟨56, true, (3213/25000)⟩, ⟨478, true, (122007/1000000)⟩, ⟨468, true, (4161/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨467, true, (4081/40000)⟩, ⟨179, true, (26813/200000)⟩, ⟨57, true, (64153/500000)⟩, ⟨237, true, (108747/500000)⟩, ⟨236, true, (125569/1000000)⟩, ⟨56, true, (3213/25000)⟩, ⟨478, true, (122007/1000000)⟩, ⟨468, true, (4161/20000)⟩, ⟨567, true, (19763/200000)⟩, ⟨356, true, (18443/50000)⟩, ⟨169, true, (13613/100000)⟩, ⟨167, true, (16019/125000)⟩, ⟨156, true, (2696/15625)⟩, ⟨145, true, (144147/500000)⟩, ⟨245, true, (64177/200000)⟩, ⟨18, true, (72069/250000)⟩, ⟨34, true, (77147/200000)⟩, ⟨168, true, (25569/250000)⟩, ⟨157, true, (51147/500000)⟩, ⟨47, true, (15737/125000)⟩, ⟨256, true, (3099/25000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (158037/1000000)⟩, ⟨59, true, (3423/31250)⟩, ⟨138, true, (26321/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨568, true, (10533/31250)⟩, ⟨48, true, (73277/200000)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 22, 23, 28, 29, 30, 32, 34, 35, 39, 43, 55, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [33, 12, 59, 20, 62, 21, 24], ⟨368, true, (95361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [32, 46, 52, 55, 5, 21, 59], ⟨267, true, (50423/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 20, 50, 52, 18, 73, 72], ⟨37, true, (36701/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 21, 51, 53, 71, 8, 69], ⟨67, true, (98871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [34, 22, 52, 54, 31, 71, 19], ⟨78, true, (92387/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [35, 23, 53, 55, 60, 26, 29], ⟨378, true, (47911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [36, 24, 54, 56, 13, 32, 23], ⟨678, true, (501/3125)⟩⟩, ⟨.polynomial 36, [79, 12, 27], ⟨25, true, (8637/25000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (8637/25000)⟩, ⟨678, true, (501/3125)⟩, ⟨378, true, (47911/500000)⟩, ⟨78, true, (92387/250000)⟩, ⟨67, true, (98871/1000000)⟩, ⟨37, true, (36701/100000)⟩, ⟨267, true, (50423/500000)⟩, ⟨368, true, (95361/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [27, 10, 58], ⟨45, true, (173601/500000)⟩⟩, ⟨.polynomial 38, [77, 73, 16], ⟨48, true, (7881/20000)⟩⟩, ⟨.polynomial 51, [13, 70, 64], ⟨235, true, (201747/500000)⟩⟩, ⟨.polynomial 39, [15, 70, 63], ⟨123, true, (311569/1000000)⟩⟩, ⟨.polynomial 40, [71, 10, 23], ⟨127, true, (160999/500000)⟩⟩, ⟨.polynomial 41, [72, 71, 23], ⟨129, true, (32213/100000)⟩⟩, ⟨.polynomial 52, [64, 14, 22], ⟨456, true, (3673/12500)⟩⟩, ⟨.polynomial 42, [23, 61, 8], ⟨568, true, (70427/200000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (70427/200000)⟩, ⟨456, true, (3673/12500)⟩, ⟨129, true, (32213/100000)⟩, ⟨127, true, (160999/500000)⟩, ⟨123, true, (311569/1000000)⟩, ⟨235, true, (201747/500000)⟩, ⟨48, true, (7881/20000)⟩, ⟨45, true, (173601/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 53, [90, 83, 8, 41, 58], ⟨28, true, (56089/500000)⟩⟩, ⟨.polynomial 0, [88, 82, 87, 40, 58], ⟨15, true, (113307/1000000)⟩⟩, ⟨.polynomial 1, [9, 82, 86, 85, 58], ⟨56, true, (32149/250000)⟩⟩, ⟨.polynomial 4, [93, 40, 90, 81, 56], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 5, [8, 75, 82, 76, 58], ⟨138, true, (5277/50000)⟩⟩, ⟨.polynomial 6, [13, 75, 92, 81, 58], ⟨57, true, (2006/15625)⟩⟩, ⟨.polynomial 7, [93, 69, 4, 75, 54], ⟨59, true, (109703/1000000)⟩⟩, ⟨.polynomial 43, [11, 45, 9, 79, 57], ⟨139, true, (216937/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (216937/1000000)⟩, ⟨59, true, (109703/1000000)⟩, ⟨57, true, (2006/15625)⟩, ⟨138, true, (5277/50000)⟩, ⟨38, true, (1528/15625)⟩, ⟨56, true, (32149/250000)⟩, ⟨15, true, (113307/1000000)⟩, ⟨28, true, (56089/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 10, [85, 71, 10, 37, 57], ⟨149, true, (164317/1000000)⟩⟩, ⟨.polynomial 11, [5, 74, 92, 80, 65], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 54, [40, 90, 11, 9, 46, 16, 65], ⟨246, true, (127383/1000000)⟩⟩, ⟨.polynomial 55, [1, 99, 94, 31, 7, 47, 69], ⟨268, true, (123631/1000000)⟩⟩, ⟨.polynomial 17, [99, 86, 81, 100, 5, 32, 69], ⟨256, true, (124223/1000000)⟩⟩, ⟨.polynomial 44, [90, 83, 77, 18, 16, 86, 61], ⟨247, true, (27697/200000)⟩⟩, ⟨.polynomial 45, [21, 29, 79, 99, 20, 39, 69], ⟨346, true, (213473/1000000)⟩⟩, ⟨.polynomial 46, [102, 37, 5, 50, 11, 81, 70], ⟨347, true, (60513/500000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (60513/500000)⟩, ⟨346, true, (213473/1000000)⟩, ⟨247, true, (27697/200000)⟩, ⟨256, true, (124223/1000000)⟩, ⟨268, true, (123631/1000000)⟩, ⟨246, true, (127383/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (164317/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [14, 38, 47, 82, 99, 80, 61], ⟨47, true, (1591/12500)⟩⟩, ⟨.polynomial 47, [21, 78, 9, 93, 19, 87, 68], ⟨157, true, (5253/50000)⟩⟩, ⟨.polynomial 48, [8, 100, 101, 86, 14, 46, 76], ⟨168, true, (103263/1000000)⟩⟩, ⟨.polynomial 56, [109, 81, 24, 30, 27, 29, 77], ⟨278, true, (108879/500000)⟩⟩, ⟨.polynomial 23, [108, 17, 7], ⟨25, true, (345819/1000000)⟩⟩, ⟨.polynomial 24, [106, 105, 6], ⟨34, true, (399473/1000000)⟩⟩, ⟨.polynomial 27, [5, 16, 88], ⟨45, true, (43583/125000)⟩⟩, ⟨.polynomial 29, [105, 103, 4], ⟨18, true, (289263/1000000)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (289263/1000000)⟩, ⟨45, true, (43583/125000)⟩, ⟨34, true, (399473/1000000)⟩, ⟨25, true, (345819/1000000)⟩, ⟨278, true, (108879/500000)⟩, ⟨168, true, (103263/1000000)⟩, ⟨157, true, (5253/50000)⟩, ⟨47, true, (1591/12500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨18, true, (289263/1000000)⟩, ⟨45, true, (43583/125000)⟩, ⟨34, true, (399473/1000000)⟩, ⟨25, true, (345819/1000000)⟩, ⟨278, true, (108879/500000)⟩, ⟨168, true, (103263/1000000)⟩, ⟨157, true, (5253/50000)⟩, ⟨47, true, (1591/12500)⟩, ⟨347, true, (60513/500000)⟩, ⟨247, true, (27697/200000)⟩, ⟨256, true, (124223/1000000)⟩, ⟨268, true, (123631/1000000)⟩, ⟨246, true, (127383/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (164317/1000000)⟩, ⟨139, true, (216937/1000000)⟩, ⟨59, true, (109703/1000000)⟩, ⟨57, true, (2006/15625)⟩, ⟨138, true, (5277/50000)⟩, ⟨38, true, (1528/15625)⟩, ⟨56, true, (32149/250000)⟩, ⟨15, true, (113307/1000000)⟩, ⟨568, true, (70427/200000)⟩, ⟨129, true, (32213/100000)⟩, ⟨235, true, (201747/500000)⟩, ⟨48, true, (7881/20000)⟩, ⟨78, true, (92387/250000)⟩, ⟨67, true, (98871/1000000)⟩, ⟨37, true, (36701/100000)⟩, ⟨267, true, (50423/500000)⟩, ⟨179, true, (26813/200000)⟩, ⟨156, true, (2696/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 35, 36, 37, 38, 41, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [9, 63, 54], ⟨245, true, (64897/200000)⟩⟩, ⟨.polynomial 50, [11, 63, 32], ⟨125, true, (389767/1000000)⟩⟩, ⟨.polynomial 57, [65, 6, 52], ⟨258, true, (201879/500000)⟩⟩, ⟨.polynomial 58, [65, 14, 8], ⟨128, true, (159947/500000)⟩⟩, ⟨.polynomial 32, [58, 56, 10], ⟨145, true, (14553/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [53, 17, 76, 80, 26, 3, 0], ⟨156, true, (174527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [38, 35, 33, 81, 74, 29, 36], ⟨169, true, (5573/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [54, 68, 73, 82, 81, 31, 64], ⟨356, true, (369453/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (369453/1000000)⟩, ⟨169, true, (5573/40000)⟩, ⟨156, true, (174527/1000000)⟩, ⟨145, true, (14553/50000)⟩, ⟨128, true, (159947/500000)⟩, ⟨258, true, (201879/500000)⟩, ⟨125, true, (389767/1000000)⟩, ⟨245, true, (64897/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 69, 74, 83, 25, 71, 57], ⟨567, true, (24733/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 1, 29, 81, 34, 68, 62], ⟨468, true, (27487/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 68, 27, 38, 35, 69, 63], ⟨478, true, (62471/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [55, 1, 78, 82, 12, 81], ⟨56, true, (128777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [55, 34, 79, 0, 89, 36, 77], ⟨236, true, (15743/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [56, 63, 39, 30, 90, 37, 78], ⟨237, true, (22391/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [55, 72, 77, 0, 17, 88], ⟨57, true, (5137/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 73, 78, 1, 38, 30, 66], ⟨179, true, (68303/500000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (68303/500000)⟩, ⟨57, true, (5137/40000)⟩, ⟨237, true, (22391/100000)⟩, ⟨236, true, (15743/125000)⟩, ⟨56, true, (128777/1000000)⟩, ⟨478, true, (62471/500000)⟩, ⟨468, true, (27487/125000)⟩, ⟨567, true, (24733/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [56, 72, 78, 3, 25, 24, 68], ⟨467, true, (51679/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [54, 11, 79, 27, 82, 30, 35], ⟨368, true, (95403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [53, 67, 73, 76, 5, 28, 79], ⟨267, true, (4037/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 25, 71, 73, 21, 93, 92], ⟨37, true, (370101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 26, 72, 74, 91, 8, 89], ⟨67, true, (49457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 27, 73, 75, 46, 91, 21], ⟨78, true, (187869/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [56, 28, 74, 76, 81, 35, 40], ⟨378, true, (19173/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [57, 29, 75, 77, 13, 45, 28], ⟨678, true, (20773/125000)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (20773/125000)⟩, ⟨378, true, (19173/200000)⟩, ⟨78, true, (187869/500000)⟩, ⟨67, true, (49457/500000)⟩, ⟨37, true, (370101/1000000)⟩, ⟨267, true, (4037/40000)⟩, ⟨368, true, (95403/1000000)⟩, ⟨467, true, (51679/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [99, 12, 34], ⟨25, true, (173/500)⟩⟩, ⟨.polynomial 37, [32, 10, 79], ⟨45, true, (69741/200000)⟩⟩, ⟨.polynomial 38, [97, 93, 16], ⟨48, true, (50737/125000)⟩⟩, ⟨.polynomial 51, [13, 90, 85], ⟨235, true, (40991/100000)⟩⟩, ⟨.polynomial 39, [15, 90, 84], ⟨123, true, (38993/125000)⟩⟩, ⟨.polynomial 59, [39, 91, 23], ⟨125, true, (1567/4000)⟩⟩, ⟨.polynomial 41, [92, 91, 23], ⟨129, true, (13013/40000)⟩⟩, ⟨.polynomial 52, [85, 14, 22], ⟨456, true, (29529/100000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (29529/100000)⟩, ⟨129, true, (13013/40000)⟩, ⟨125, true, (1567/4000)⟩, ⟨123, true, (38993/125000)⟩, ⟨235, true, (40991/100000)⟩, ⟨48, true, (50737/125000)⟩, ⟨45, true, (69741/200000)⟩, ⟨25, true, (173/500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨456, true, (29529/100000)⟩, ⟨129, true, (13013/40000)⟩, ⟨125, true, (1567/4000)⟩, ⟨123, true, (38993/125000)⟩, ⟨235, true, (40991/100000)⟩, ⟨48, true, (50737/125000)⟩, ⟨45, true, (69741/200000)⟩, ⟨25, true, (173/500)⟩, ⟨678, true, (20773/125000)⟩, ⟨378, true, (19173/200000)⟩, ⟨78, true, (187869/500000)⟩, ⟨67, true, (49457/500000)⟩, ⟨37, true, (370101/1000000)⟩, ⟨267, true, (4037/40000)⟩, ⟨368, true, (95403/1000000)⟩, ⟨179, true, (68303/500000)⟩, ⟨236, true, (15743/125000)⟩, ⟨478, true, (62471/500000)⟩, ⟨567, true, (24733/250000)⟩, ⟨356, true, (369453/1000000)⟩, ⟨156, true, (174527/1000000)⟩, ⟨145, true, (14553/50000)⟩, ⟨128, true, (159947/500000)⟩, ⟨258, true, (201879/500000)⟩, ⟨245, true, (64897/200000)⟩, ⟨18, true, (289263/1000000)⟩, ⟨47, true, (1591/12500)⟩, ⟨256, true, (124223/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (164317/1000000)⟩, ⟨59, true, (109703/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 23, 24, 26, 27, 28, 29, 31, 32, 39, 42, 45, 46, 48, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 42, [18, 50, 8], ⟨568, true, (89529/250000)⟩⟩, ⟨.polynomial 53, [78, 71, 8, 32, 47], ⟨28, true, (1403/12500)⟩⟩, ⟨.polynomial 0, [76, 70, 75, 32, 47], ⟨15, true, (113363/1000000)⟩⟩, ⟨.polynomial 1, [9, 70, 74, 73, 47], ⟨56, true, (64391/500000)⟩⟩, ⟨.polynomial 5, [7, 63, 69, 64, 46], ⟨138, true, (105593/1000000)⟩⟩, ⟨.polynomial 6, [12, 63, 79, 68, 46], ⟨57, true, (2007/15625)⟩⟩, ⟨.polynomial 7, [80, 57, 3, 63, 42], ⟨59, true, (109721/1000000)⟩⟩, ⟨.polynomial 43, [10, 36, 8, 67, 45], ⟨139, true, (44167/200000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (44167/200000)⟩, ⟨59, true, (109721/1000000)⟩, ⟨57, true, (2007/15625)⟩, ⟨138, true, (105593/1000000)⟩, ⟨56, true, (64391/500000)⟩, ⟨15, true, (113363/1000000)⟩, ⟨28, true, (1403/12500)⟩, ⟨568, true, (89529/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [72, 59, 9, 29, 45], ⟨149, true, (83251/500000)⟩⟩, ⟨.polynomial 54, [33, 76, 9, 7, 36, 14, 52], ⟨246, true, (129769/1000000)⟩⟩, ⟨.polynomial 55, [38, 85, 80, 26, 41, 37, 56], ⟨268, true, (123957/1000000)⟩⟩, ⟨.polynomial 17, [85, 72, 68, 86, 4, 27, 56], ⟨256, true, (4971/40000)⟩⟩, ⟨.polynomial 45, [18, 26, 65, 84, 17, 31, 55], ⟨346, true, (218913/1000000)⟩⟩, ⟨.polynomial 46, [87, 30, 41, 39, 44, 67, 56], ⟨347, true, (7719/62500)⟩⟩, ⟨.polynomial 20, [11, 31, 39, 68, 84, 66, 47], ⟨47, true, (63901/500000)⟩⟩, ⟨.polynomial 60, [17, 32, 37, 69, 38, 67, 48], ⟨247, true, (140677/1000000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (140677/1000000)⟩, ⟨47, true, (63901/500000)⟩, ⟨347, true, (7719/62500)⟩, ⟨346, true, (218913/1000000)⟩, ⟨256, true, (4971/40000)⟩, ⟨268, true, (123957/1000000)⟩, ⟨246, true, (129769/1000000)⟩, ⟨149, true, (83251/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [19, 65, 8, 79, 17, 74, 55], ⟨157, true, (52991/500000)⟩⟩, ⟨.polynomial 48, [45, 86, 87, 73, 48, 37, 63], ⟨168, true, (20697/200000)⟩⟩, ⟨.polynomial 56, [95, 68, 22, 28, 25, 27, 64], ⟨278, true, (27929/125000)⟩⟩, ⟨.polynomial 23, [94, 15, 7], ⟨25, true, (346057/1000000)⟩⟩, ⟨.polynomial 24, [92, 91, 7], ⟨34, true, (404913/1000000)⟩⟩, ⟨.polynomial 27, [6, 15, 75], ⟨45, true, (1397/4000)⟩⟩, ⟨.polynomial 29, [91, 89, 4], ⟨18, true, (57897/200000)⟩⟩, ⟨.polynomial 49, [7, 86, 77], ⟨245, true, (326677/1000000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (326677/1000000)⟩, ⟨18, true, (57897/200000)⟩, ⟨45, true, (1397/4000)⟩, ⟨34, true, (404913/1000000)⟩, ⟨25, true, (346057/1000000)⟩, ⟨278, true, (27929/125000)⟩, ⟨168, true, (20697/200000)⟩, ⟨157, true, (52991/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [12, 86, 44], ⟨125, true, (195901/500000)⟩⟩, ⟨.polynomial 57, [88, 6, 75], ⟨258, true, (51179/125000)⟩⟩, ⟨.polynomial 58, [88, 15, 8], ⟨128, true, (160221/500000)⟩⟩, ⟨.polynomial 32, [81, 79, 10], ⟨145, true, (145991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [76, 18, 99, 103, 25, 3, 0], ⟨156, true, (87483/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [61, 42, 40, 104, 97, 30, 44], ⟨169, true, (35077/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 91, 96, 105, 104, 34, 87], ⟨356, true, (370529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 92, 97, 106, 25, 94, 80], ⟨567, true, (98943/1000000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (98943/1000000)⟩, ⟨356, true, (370529/1000000)⟩, ⟨169, true, (35077/250000)⟩, ⟨156, true, (87483/500000)⟩, ⟨145, true, (145991/500000)⟩, ⟨128, true, (160221/500000)⟩, ⟨258, true, (51179/125000)⟩, ⟨125, true, (195901/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨567, true, (98943/1000000)⟩, ⟨356, true, (370529/1000000)⟩, ⟨169, true, (35077/250000)⟩, ⟨156, true, (87483/500000)⟩, ⟨145, true, (145991/500000)⟩, ⟨128, true, (160221/500000)⟩, ⟨258, true, (51179/125000)⟩, ⟨245, true, (326677/1000000)⟩, ⟨18, true, (57897/200000)⟩, ⟨45, true, (1397/4000)⟩, ⟨34, true, (404913/1000000)⟩, ⟨25, true, (346057/1000000)⟩, ⟨168, true, (20697/200000)⟩, ⟨157, true, (52991/500000)⟩, ⟨247, true, (140677/1000000)⟩, ⟨47, true, (63901/500000)⟩, ⟨347, true, (7719/62500)⟩, ⟨256, true, (4971/40000)⟩, ⟨149, true, (83251/500000)⟩, ⟨139, true, (44167/200000)⟩, ⟨59, true, (109721/1000000)⟩, ⟨57, true, (2007/15625)⟩, ⟨138, true, (105593/1000000)⟩, ⟨56, true, (64391/500000)⟩, ⟨568, true, (89529/250000)⟩, ⟨129, true, (13013/40000)⟩, ⟨235, true, (40991/100000)⟩, ⟨48, true, (50737/125000)⟩, ⟨78, true, (187869/500000)⟩, ⟨37, true, (370101/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 31, 33, 36, 37, 42, 44, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 1, 23, 72, 27, 59, 53], ⟨468, true, (225273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [47, 59, 22, 30, 28, 60, 54], ⟨478, true, (126199/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [46, 1, 69, 73, 11, 72], ⟨56, true, (128849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [46, 27, 70, 0, 80, 29, 68], ⟨236, true, (1013/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [47, 54, 32, 25, 81, 30, 69], ⟨237, true, (228853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [46, 63, 68, 0, 16, 79], ⟨57, true, (25691/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [47, 64, 69, 1, 31, 25, 57], ⟨179, true, (68741/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [47, 63, 69, 3, 21, 23, 59], ⟨467, true, (6501/62500)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (6501/62500)⟩, ⟨179, true, (68741/500000)⟩, ⟨57, true, (25691/200000)⟩, ⟨237, true, (228853/1000000)⟩, ⟨236, true, (1013/8000)⟩, ⟨56, true, (128849/1000000)⟩, ⟨478, true, (126199/1000000)⟩, ⟨468, true, (225273/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [45, 11, 70, 25, 73, 38, 30], ⟨368, true, (23853/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [44, 58, 64, 67, 5, 26, 70], ⟨267, true, (20203/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 23, 62, 64, 20, 84, 83], ⟨37, true, (371323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 24, 63, 65, 82, 8, 80], ⟨67, true, (49463/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 25, 64, 66, 39, 82, 20], ⟨78, true, (75657/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [47, 26, 65, 67, 72, 43, 35], ⟨378, true, (95873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [48, 27, 66, 68, 13, 38, 26], ⟨678, true, (4213/25000)⟩⟩, ⟨.polynomial 36, [90, 12, 32], ⟨25, true, (86531/250000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (86531/250000)⟩, ⟨678, true, (4213/25000)⟩, ⟨378, true, (95873/1000000)⟩, ⟨78, true, (75657/200000)⟩, ⟨67, true, (49463/500000)⟩, ⟨37, true, (371323/1000000)⟩, ⟨267, true, (20203/200000)⟩, ⟨368, true, (23853/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [31, 10, 70], ⟨45, true, (349257/1000000)⟩⟩, ⟨.polynomial 38, [88, 84, 16], ⟨48, true, (411273/1000000)⟩⟩, ⟨.polynomial 51, [13, 81, 76], ⟨235, true, (414853/1000000)⟩⟩, ⟨.polynomial 39, [15, 81, 75], ⟨123, true, (2501/8000)⟩⟩, ⟨.polynomial 59, [37, 82, 23], ⟨125, true, (392241/1000000)⟩⟩, ⟨.polynomial 41, [83, 82, 23], ⟨129, true, (81577/250000)⟩⟩, ⟨.polynomial 52, [76, 14, 22], ⟨456, true, (295959/1000000)⟩⟩, ⟨.polynomial 42, [23, 73, 8], ⟨568, true, (360463/1000000)⟩⟩]
def state28 : List Endpoint := [⟨568, true, (360463/1000000)⟩, ⟨456, true, (295959/1000000)⟩, ⟨129, true, (81577/250000)⟩, ⟨125, true, (392241/1000000)⟩, ⟨123, true, (2501/8000)⟩, ⟨235, true, (414853/1000000)⟩, ⟨48, true, (411273/1000000)⟩, ⟨45, true, (349257/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [101, 94, 8, 55, 70], ⟨28, true, (56127/500000)⟩⟩, ⟨.polynomial 0, [99, 93, 98, 45, 70], ⟨15, true, (113369/1000000)⟩⟩, ⟨.polynomial 1, [9, 93, 97, 96, 70], ⟨56, true, (2577/20000)⟩⟩, ⟨.polynomial 5, [7, 86, 92, 87, 69], ⟨138, true, (105689/1000000)⟩⟩, ⟨.polynomial 6, [12, 86, 102, 91, 69], ⟨57, true, (128463/1000000)⟩⟩, ⟨.polynomial 7, [103, 80, 3, 86, 65], ⟨59, true, (109723/1000000)⟩⟩, ⟨.polynomial 43, [10, 48, 8, 90, 68], ⟨139, true, (27779/125000)⟩⟩, ⟨.polynomial 10, [95, 82, 9, 35, 68], ⟨149, true, (83603/500000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (83603/500000)⟩, ⟨139, true, (27779/125000)⟩, ⟨59, true, (109723/1000000)⟩, ⟨57, true, (128463/1000000)⟩, ⟨138, true, (105689/1000000)⟩, ⟨56, true, (2577/20000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨28, true, (56127/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [39, 99, 9, 7, 49, 14, 75], ⟨246, true, (65439/500000)⟩⟩, ⟨.polynomial 55, [63, 108, 103, 29, 64, 50, 79], ⟨268, true, (62251/500000)⟩⟩, ⟨.polynomial 17, [108, 95, 91, 109, 4, 30, 79], ⟨256, true, (31091/250000)⟩⟩, ⟨.polynomial 45, [18, 26, 88, 107, 17, 36, 78], ⟨346, true, (55437/250000)⟩⟩, ⟨.polynomial 46, [110, 34, 66, 51, 67, 90, 79], ⟨347, true, (62279/500000)⟩⟩, ⟨.polynomial 20, [11, 35, 45, 91, 107, 89, 70], ⟨47, true, (128001/1000000)⟩⟩, ⟨.polynomial 60, [17, 36, 43, 92, 44, 90, 71], ⟨247, true, (4439/31250)⟩⟩, ⟨.polynomial 47, [19, 88, 8, 102, 17, 97, 78], ⟨157, true, (2659/25000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (2659/25000)⟩, ⟨247, true, (4439/31250)⟩, ⟨47, true, (128001/1000000)⟩, ⟨347, true, (62279/500000)⟩, ⟨346, true, (55437/250000)⟩, ⟨256, true, (31091/250000)⟩, ⟨268, true, (62251/500000)⟩, ⟨246, true, (65439/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨157, true, (2659/25000)⟩, ⟨247, true, (4439/31250)⟩, ⟨47, true, (128001/1000000)⟩, ⟨347, true, (62279/500000)⟩, ⟨346, true, (55437/250000)⟩, ⟨256, true, (31091/250000)⟩, ⟨268, true, (62251/500000)⟩, ⟨246, true, (65439/500000)⟩, ⟨149, true, (83603/500000)⟩, ⟨139, true, (27779/125000)⟩, ⟨59, true, (109723/1000000)⟩, ⟨57, true, (128463/1000000)⟩, ⟨138, true, (105689/1000000)⟩, ⟨56, true, (2577/20000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨568, true, (360463/1000000)⟩, ⟨129, true, (81577/250000)⟩, ⟨235, true, (414853/1000000)⟩, ⟨48, true, (411273/1000000)⟩, ⟨25, true, (86531/250000)⟩, ⟨378, true, (95873/1000000)⟩, ⟨78, true, (75657/200000)⟩, ⟨67, true, (49463/500000)⟩, ⟨37, true, (371323/1000000)⟩, ⟨267, true, (20203/200000)⟩, ⟨179, true, (68741/500000)⟩, ⟨156, true, (87483/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 24, 26, 27, 28, 29, 30, 33, 43, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [27, 65, 66, 52, 28, 26, 42], ⟨168, true, (103533/1000000)⟩⟩, ⟨.polynomial 56, [74, 47, 18, 22, 20, 21, 43], ⟨278, true, (226773/1000000)⟩⟩, ⟨.polynomial 23, [73, 15, 7], ⟨25, true, (173107/500000)⟩⟩, ⟨.polynomial 24, [71, 70, 7], ⟨34, true, (101937/250000)⟩⟩, ⟨.polynomial 27, [6, 15, 54], ⟨45, true, (43683/125000)⟩⟩, ⟨.polynomial 29, [70, 68, 4], ⟨18, true, (289533/1000000)⟩⟩, ⟨.polynomial 49, [7, 65, 56], ⟨245, true, (20503/62500)⟩⟩, ⟨.polynomial 50, [12, 65, 33], ⟨125, true, (39233/100000)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (39233/100000)⟩, ⟨245, true, (20503/62500)⟩, ⟨18, true, (289533/1000000)⟩, ⟨45, true, (43683/125000)⟩, ⟨34, true, (101937/250000)⟩, ⟨25, true, (173107/500000)⟩, ⟨278, true, (226773/1000000)⟩, ⟨168, true, (103533/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [67, 6, 54], ⟨258, true, (412773/1000000)⟩⟩, ⟨.polynomial 58, [67, 15, 8], ⟨128, true, (64207/200000)⟩⟩, ⟨.polynomial 32, [60, 58, 10], ⟨145, true, (7309/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [55, 18, 78, 82, 25, 3, 0], ⟨156, true, (43773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [41, 36, 34, 83, 76, 28, 37], ⟨169, true, (70313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 70, 75, 84, 83, 30, 66], ⟨356, true, (371357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 71, 76, 85, 25, 73, 59], ⟨567, true, (19789/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 1, 28, 83, 33, 70, 64], ⟨468, true, (227847/1000000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (227847/1000000)⟩, ⟨567, true, (19789/200000)⟩, ⟨356, true, (371357/1000000)⟩, ⟨169, true, (70313/500000)⟩, ⟨156, true, (43773/250000)⟩, ⟨145, true, (7309/25000)⟩, ⟨128, true, (64207/200000)⟩, ⟨258, true, (412773/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 70, 27, 39, 34, 71, 65], ⟨478, true, (12677/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [57, 1, 80, 84, 12, 83], ⟨56, true, (32219/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 33, 81, 0, 91, 35, 79], ⟨236, true, (2543/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 65, 40, 30, 92, 36, 80], ⟨237, true, (57977/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [57, 74, 79, 0, 17, 90], ⟨57, true, (64237/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [58, 75, 80, 1, 37, 30, 68], ⟨179, true, (8611/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 74, 80, 3, 23, 25, 70], ⟨467, true, (52179/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [56, 11, 81, 28, 84, 50, 35], ⟨368, true, (23857/250000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (23857/250000)⟩, ⟨467, true, (52179/500000)⟩, ⟨179, true, (8611/62500)⟩, ⟨57, true, (64237/500000)⟩, ⟨237, true, (57977/250000)⟩, ⟨236, true, (2543/20000)⟩, ⟨56, true, (32219/250000)⟩, ⟨478, true, (12677/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [56, 69, 75, 78, 5, 29, 81], ⟨267, true, (101091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 25, 73, 75, 21, 95, 94], ⟨37, true, (371943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 26, 74, 76, 93, 8, 91], ⟨67, true, (9893/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 27, 75, 77, 45, 93, 21], ⟨78, true, (37941/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [59, 28, 76, 78, 12, 43, 27], ⟨678, true, (42377/250000)⟩⟩, ⟨.polynomial 36, [100, 11, 34], ⟨25, true, (1082/3125)⟩⟩, ⟨.polynomial 37, [32, 9, 80], ⟨45, true, (13979/40000)⟩⟩, ⟨.polynomial 38, [98, 94, 15], ⟨48, true, (413847/1000000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (413847/1000000)⟩, ⟨45, true, (13979/40000)⟩, ⟨25, true, (1082/3125)⟩, ⟨678, true, (42377/250000)⟩, ⟨78, true, (37941/100000)⟩, ⟨67, true, (9893/100000)⟩, ⟨37, true, (371943/1000000)⟩, ⟨267, true, (101091/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [12, 91, 86], ⟨235, true, (104477/250000)⟩⟩, ⟨.polynomial 39, [14, 91, 85], ⟨123, true, (6263/20000)⟩⟩, ⟨.polynomial 59, [39, 92, 22], ⟨125, true, (49057/125000)⟩⟩, ⟨.polynomial 41, [93, 92, 22], ⟨129, true, (163313/500000)⟩⟩, ⟨.polynomial 52, [86, 13, 21], ⟨456, true, (296303/1000000)⟩⟩, ⟨.polynomial 42, [22, 83, 8], ⟨568, true, (361453/1000000)⟩⟩, ⟨.polynomial 53, [111, 104, 8, 66, 80], ⟨28, true, (112267/1000000)⟩⟩, ⟨.polynomial 1, [8, 102, 106, 105, 79], ⟨56, true, (128877/1000000)⟩⟩]
def state35 : List Endpoint := [⟨56, true, (128877/1000000)⟩, ⟨28, true, (112267/1000000)⟩, ⟨568, true, (361453/1000000)⟩, ⟨456, true, (296303/1000000)⟩, ⟨129, true, (163313/500000)⟩, ⟨125, true, (49057/125000)⟩, ⟨123, true, (6263/20000)⟩, ⟨235, true, (104477/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨56, true, (128877/1000000)⟩, ⟨28, true, (112267/1000000)⟩, ⟨568, true, (361453/1000000)⟩, ⟨456, true, (296303/1000000)⟩, ⟨129, true, (163313/500000)⟩, ⟨125, true, (49057/125000)⟩, ⟨123, true, (6263/20000)⟩, ⟨235, true, (104477/250000)⟩, ⟨48, true, (413847/1000000)⟩, ⟨45, true, (13979/40000)⟩, ⟨25, true, (1082/3125)⟩, ⟨78, true, (37941/100000)⟩, ⟨67, true, (9893/100000)⟩, ⟨37, true, (371943/1000000)⟩, ⟨267, true, (101091/1000000)⟩, ⟨368, true, (23857/250000)⟩, ⟨179, true, (8611/62500)⟩, ⟨236, true, (2543/20000)⟩, ⟨478, true, (12677/100000)⟩, ⟨356, true, (371357/1000000)⟩, ⟨156, true, (43773/250000)⟩, ⟨145, true, (7309/25000)⟩, ⟨128, true, (64207/200000)⟩, ⟨258, true, (412773/1000000)⟩, ⟨245, true, (20503/62500)⟩, ⟨18, true, (289533/1000000)⟩, ⟨47, true, (128001/1000000)⟩, ⟨256, true, (31091/250000)⟩, ⟨149, true, (83603/500000)⟩, ⟨59, true, (109723/1000000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 21, 23, 26, 28, 29, 30, 31, 33, 34, 42, 45, 48, 50, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 5, [6, 59, 65, 60, 42], ⟨138, true, (105763/1000000)⟩⟩, ⟨.polynomial 6, [11, 59, 75, 64, 42], ⟨57, true, (128477/1000000)⟩⟩, ⟨.polynomial 43, [8, 30, 6, 62, 40], ⟨139, true, (111371/500000)⟩⟩, ⟨.polynomial 10, [67, 54, 7, 24, 40], ⟨149, true, (33493/200000)⟩⟩, ⟨.polynomial 54, [28, 71, 7, 5, 31, 12, 47], ⟨246, true, (131479/1000000)⟩⟩, ⟨.polynomial 17, [79, 66, 62, 80, 34, 22, 50], ⟨256, true, (7777/62500)⟩⟩, ⟨.polynomial 45, [15, 21, 59, 78, 14, 25, 49], ⟨346, true, (223257/1000000)⟩⟩, ⟨.polynomial 46, [81, 25, 38, 33, 39, 61, 50], ⟨347, true, (15629/125000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (15629/125000)⟩, ⟨346, true, (223257/1000000)⟩, ⟨256, true, (7777/62500)⟩, ⟨246, true, (131479/1000000)⟩, ⟨149, true, (33493/200000)⟩, ⟨139, true, (111371/500000)⟩, ⟨57, true, (128477/1000000)⟩, ⟨138, true, (105763/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 20, [38, 26, 33, 62, 78, 60, 42], ⟨47, true, (32021/250000)⟩⟩, ⟨.polynomial 60, [14, 27, 31, 63, 32, 61, 43], ⟨247, true, (71397/500000)⟩⟩, ⟨.polynomial 47, [16, 59, 7, 73, 14, 68, 49], ⟨157, true, (106527/1000000)⟩⟩, ⟨.polynomial 48, [42, 80, 81, 67, 43, 31, 57], ⟨168, true, (25887/250000)⟩⟩, ⟨.polynomial 23, [87, 12, 6], ⟨25, true, (346309/1000000)⟩⟩, ⟨.polynomial 24, [85, 84, 6], ⟨34, true, (409257/1000000)⟩⟩, ⟨.polynomial 27, [5, 12, 68], ⟨45, true, (349561/1000000)⟩⟩, ⟨.polynomial 29, [84, 82, 3], ⟨18, true, (72387/250000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (72387/250000)⟩, ⟨45, true, (349561/1000000)⟩, ⟨34, true, (409257/1000000)⟩, ⟨25, true, (346309/1000000)⟩, ⟨168, true, (25887/250000)⟩, ⟨157, true, (106527/1000000)⟩, ⟨247, true, (71397/500000)⟩, ⟨47, true, (32021/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [6, 79, 70], ⟨245, true, (164397/500000)⟩⟩, ⟨.polynomial 50, [11, 79, 37], ⟨125, true, (98131/250000)⟩⟩, ⟨.polynomial 32, [72, 70, 7], ⟨145, true, (292527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [67, 14, 90, 94, 49, 1, 0], ⟨156, true, (175141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [53, 34, 32, 95, 88, 24, 36], ⟨169, true, (14073/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 82, 87, 96, 95, 28, 78], ⟨356, true, (37187/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 83, 88, 97, 20, 85, 71], ⟨567, true, (24737/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 1, 23, 95, 31, 82, 76], ⟨468, true, (1833/8000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (1833/8000)⟩, ⟨567, true, (24737/250000)⟩, ⟨356, true, (37187/100000)⟩, ⟨169, true, (14073/100000)⟩, ⟨156, true, (175141/1000000)⟩, ⟨145, true, (292527/1000000)⟩, ⟨125, true, (98131/250000)⟩, ⟨245, true, (164397/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 82, 22, 37, 32, 83, 77], ⟨478, true, (127043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [69, 1, 92, 96, 10, 95], ⟨56, true, (16111/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 28, 93, 0, 103, 33, 91], ⟨236, true, (63737/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [70, 77, 38, 25, 104, 34, 92], ⟨237, true, (233643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [69, 86, 91, 0, 15, 102], ⟨57, true, (64243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [70, 87, 92, 1, 33, 26, 80], ⟨179, true, (68939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [70, 86, 92, 3, 20, 22, 82], ⟨467, true, (10453/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [68, 11, 93, 25, 96, 62, 30], ⟨368, true, (1193/12500)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (1193/12500)⟩, ⟨467, true, (10453/100000)⟩, ⟨179, true, (68939/500000)⟩, ⟨57, true, (64243/500000)⟩, ⟨237, true, (233643/1000000)⟩, ⟨236, true, (63737/500000)⟩, ⟨56, true, (16111/125000)⟩, ⟨478, true, (127043/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨368, true, (1193/12500)⟩, ⟨467, true, (10453/100000)⟩, ⟨179, true, (68939/500000)⟩, ⟨57, true, (64243/500000)⟩, ⟨237, true, (233643/1000000)⟩, ⟨236, true, (63737/500000)⟩, ⟨56, true, (16111/125000)⟩, ⟨478, true, (127043/1000000)⟩, ⟨468, true, (1833/8000)⟩, ⟨567, true, (24737/250000)⟩, ⟨356, true, (37187/100000)⟩, ⟨169, true, (14073/100000)⟩, ⟨156, true, (175141/1000000)⟩, ⟨145, true, (292527/1000000)⟩, ⟨245, true, (164397/500000)⟩, ⟨18, true, (72387/250000)⟩, ⟨34, true, (409257/1000000)⟩, ⟨168, true, (25887/250000)⟩, ⟨157, true, (106527/1000000)⟩, ⟨47, true, (32021/250000)⟩, ⟨256, true, (7777/62500)⟩, ⟨149, true, (33493/200000)⟩, ⟨568, true, (361453/1000000)⟩, ⟨48, true, (413847/1000000)⟩, ⟨59, true, (109723/1000000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 26, 28, 34, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [31, 42, 48, 51, 5, 20, 54], ⟨267, true, (101139/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 19, 46, 48, 17, 68, 67], ⟨37, true, (372267/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 20, 47, 49, 66, 8, 64], ⟨67, true, (24733/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [33, 21, 48, 50, 26, 66, 18], ⟨78, true, (47493/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 22, 49, 51, 12, 26, 21], ⟨678, true, (4249/25000)⟩⟩, ⟨.polynomial 36, [73, 11, 25], ⟨25, true, (4329/12500)⟩⟩, ⟨.polynomial 37, [25, 9, 53], ⟨45, true, (34957/100000)⟩⟩, ⟨.polynomial 38, [71, 67, 15], ⟨48, true, (3321/8000)⟩⟩]
def state40 : List Endpoint := [⟨48, true, (3321/8000)⟩, ⟨45, true, (34957/100000)⟩, ⟨25, true, (4329/12500)⟩, ⟨678, true, (4249/25000)⟩, ⟨78, true, (47493/125000)⟩, ⟨67, true, (24733/250000)⟩, ⟨37, true, (372267/1000000)⟩, ⟨267, true, (101139/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [12, 64, 59], ⟨235, true, (419643/1000000)⟩⟩, ⟨.polynomial 39, [14, 64, 58], ⟨123, true, (156737/500000)⟩⟩, ⟨.polynomial 41, [65, 64, 21], ⟨129, true, (32673/100000)⟩⟩, ⟨.polynomial 52, [58, 12, 20], ⟨456, true, (148239/500000)⟩⟩, ⟨.polynomial 42, [21, 55, 7], ⟨568, true, (90477/250000)⟩⟩, ⟨.polynomial 53, [83, 76, 7, 40, 52], ⟨28, true, (28069/250000)⟩⟩, ⟨.polynomial 1, [7, 74, 78, 77, 51], ⟨56, true, (128889/1000000)⟩⟩, ⟨.polynomial 6, [9, 66, 82, 71, 50], ⟨57, true, (128487/1000000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (128487/1000000)⟩, ⟨56, true, (128889/1000000)⟩, ⟨28, true, (28069/250000)⟩, ⟨568, true, (90477/250000)⟩, ⟨456, true, (148239/500000)⟩, ⟨129, true, (32673/100000)⟩, ⟨123, true, (156737/500000)⟩, ⟨235, true, (419643/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 43, [6, 37, 5, 69, 49], ⟨139, true, (55737/250000)⟩⟩, ⟨.polynomial 10, [74, 61, 6, 30, 49], ⟨149, true, (167567/1000000)⟩⟩, ⟨.polynomial 54, [32, 78, 6, 4, 38, 10, 54], ⟨246, true, (131797/1000000)⟩⟩, ⟨.polynomial 17, [86, 73, 69, 87, 43, 24, 57], ⟨256, true, (4979/40000)⟩⟩, ⟨.polynomial 45, [13, 20, 66, 85, 12, 30, 56], ⟨346, true, (28007/125000)⟩⟩, ⟨.polynomial 20, [46, 28, 36, 68, 84, 66, 50], ⟨47, true, (128123/1000000)⟩⟩, ⟨.polynomial 47, [12, 64, 5, 78, 11, 73, 56], ⟨157, true, (53303/500000)⟩⟩, ⟨.polynomial 48, [49, 85, 86, 72, 50, 35, 62], ⟨168, true, (103553/1000000)⟩⟩]
def state42 : List Endpoint := [⟨168, true, (103553/1000000)⟩, ⟨157, true, (53303/500000)⟩, ⟨47, true, (128123/1000000)⟩, ⟨346, true, (28007/125000)⟩, ⟨256, true, (4979/40000)⟩, ⟨246, true, (131797/1000000)⟩, ⟨149, true, (167567/1000000)⟩, ⟨139, true, (55737/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 23, [92, 9, 4], ⟨25, true, (86591/250000)⟩⟩, ⟨.polynomial 24, [90, 89, 4], ⟨34, true, (51257/125000)⟩⟩, ⟨.polynomial 27, [4, 10, 73], ⟨45, true, (34961/100000)⟩⟩, ⟨.polynomial 29, [89, 87, 3], ⟨18, true, (289553/1000000)⟩⟩, ⟨.polynomial 50, [8, 83, 40], ⟨125, true, (49077/125000)⟩⟩, ⟨.polynomial 32, [76, 74, 6], ⟨145, true, (146303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [71, 11, 94, 98, 55, 1, 0], ⟨156, true, (43791/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [59, 30, 28, 99, 92, 20, 33], ⟨169, true, (70383/500000)⟩⟩]
def state43 : List Endpoint := [⟨169, true, (70383/500000)⟩, ⟨156, true, (43791/250000)⟩, ⟨145, true, (146303/500000)⟩, ⟨125, true, (49077/125000)⟩, ⟨18, true, (289553/1000000)⟩, ⟨45, true, (34961/100000)⟩, ⟨34, true, (51257/125000)⟩, ⟨25, true, (86591/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨169, true, (70383/500000)⟩, ⟨156, true, (43791/250000)⟩, ⟨18, true, (289553/1000000)⟩, ⟨45, true, (34961/100000)⟩, ⟨34, true, (51257/125000)⟩, ⟨25, true, (86591/250000)⟩, ⟨168, true, (103553/1000000)⟩, ⟨157, true, (53303/500000)⟩, ⟨256, true, (4979/40000)⟩, ⟨149, true, (167567/1000000)⟩, ⟨139, true, (55737/250000)⟩, ⟨57, true, (128487/1000000)⟩, ⟨56, true, (128889/1000000)⟩, ⟨568, true, (90477/250000)⟩, ⟨129, true, (32673/100000)⟩, ⟨235, true, (419643/1000000)⟩, ⟨48, true, (3321/8000)⟩, ⟨78, true, (47493/125000)⟩, ⟨37, true, (372267/1000000)⟩, ⟨59, true, (109723/1000000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 19, 21, 23, 24, 28, 30, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [35, 48, 53, 62, 61, 15, 44], ⟨356, true, (372161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [36, 49, 54, 63, 12, 51, 37], ⟨567, true, (98949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 1, 14, 61, 18, 48, 42], ⟨468, true, (114887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [37, 48, 14, 21, 19, 49, 43], ⟨478, true, (63589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [36, 1, 58, 62, 7, 61], ⟨56, true, (64447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 18, 59, 0, 69, 20, 57], ⟨236, true, (63829/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [37, 43, 23, 17, 70, 21, 58], ⟨237, true, (234593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [37, 52, 57, 0, 12, 68], ⟨57, true, (128493/1000000)⟩⟩]
def state44 : List Endpoint := [⟨57, true, (128493/1000000)⟩, ⟨237, true, (234593/1000000)⟩, ⟨236, true, (63829/500000)⟩, ⟨56, true, (64447/500000)⟩, ⟨478, true, (63589/500000)⟩, ⟨468, true, (114887/500000)⟩, ⟨567, true, (98949/1000000)⟩, ⟨356, true, (372161/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [38, 53, 58, 1, 22, 18, 46], ⟨179, true, (137917/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [35, 45, 51, 54, 3, 17, 57], ⟨267, true, (101167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 17, 49, 51, 14, 71, 70], ⟨37, true, (372437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 18, 50, 52, 69, 6, 67], ⟨67, true, (98933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 19, 51, 53, 28, 69, 14], ⟨78, true, (190103/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 20, 52, 54, 10, 26, 19], ⟨678, true, (170179/1000000)⟩⟩, ⟨.polynomial 38, [72, 68, 11], ⟨48, true, (207887/500000)⟩⟩, ⟨.polynomial 51, [8, 65, 60], ⟨235, true, (420593/1000000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (420593/1000000)⟩, ⟨48, true, (207887/500000)⟩, ⟨678, true, (170179/1000000)⟩, ⟨78, true, (190103/500000)⟩, ⟨67, true, (98933/1000000)⟩, ⟨37, true, (372437/1000000)⟩, ⟨267, true, (101167/1000000)⟩, ⟨179, true, (137917/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [10, 65, 59], ⟨123, true, (156829/500000)⟩⟩, ⟨.polynomial 41, [66, 65, 17], ⟨129, true, (163383/500000)⟩⟩, ⟨.polynomial 42, [16, 55, 4], ⟨568, true, (22633/62500)⟩⟩, ⟨.polynomial 43, [2, 28, 1, 66, 47], ⟨139, true, (111519/500000)⟩⟩, ⟨.polynomial 17, [81, 68, 64, 82, 39, 14, 53], ⟨256, true, (124499/1000000)⟩⟩, ⟨.polynomial 20, [41, 17, 23, 62, 78, 60, 45], ⟨47, true, (128143/1000000)⟩⟩, ⟨.polynomial 47, [5, 58, 2, 72, 4, 67, 51], ⟨157, true, (26661/250000)⟩⟩, ⟨.polynomial 48, [44, 79, 80, 66, 45, 24, 57], ⟨168, true, (25889/250000)⟩⟩]
def state46 : List Endpoint := [⟨168, true, (25889/250000)⟩, ⟨157, true, (26661/250000)⟩, ⟨47, true, (128143/1000000)⟩, ⟨256, true, (124499/1000000)⟩, ⟨139, true, (111519/500000)⟩, ⟨568, true, (22633/62500)⟩, ⟨129, true, (163383/500000)⟩, ⟨123, true, (156829/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 27, [2, 16, 65], ⟨45, true, (87409/250000)⟩⟩, ⟨.polynomial 29, [81, 79, 1], ⟨18, true, (72389/250000)⟩⟩, ⟨.polynomial 32, [67, 65, 3], ⟨145, true, (73161/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [50, 17, 15, 89, 82, 9, 18], ⟨169, true, (140779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 76, 81, 90, 89, 12, 72], ⟨356, true, (2327/6250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 77, 82, 91, 21, 79, 65], ⟨567, true, (1979/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 1, 25, 89, 15, 76, 70], ⟨468, true, (57527/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 76, 23, 20, 16, 77, 71], ⟨478, true, (127247/1000000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (127247/1000000)⟩, ⟨468, true, (57527/250000)⟩, ⟨567, true, (1979/20000)⟩, ⟨356, true, (2327/6250)⟩, ⟨169, true, (140779/1000000)⟩, ⟨145, true, (73161/250000)⟩, ⟨18, true, (72389/250000)⟩, ⟨45, true, (87409/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨478, true, (127247/1000000)⟩, ⟨468, true, (57527/250000)⟩, ⟨567, true, (1979/20000)⟩, ⟨169, true, (140779/1000000)⟩, ⟨145, true, (73161/250000)⟩, ⟨18, true, (72389/250000)⟩, ⟨45, true, (87409/250000)⟩, ⟨168, true, (25889/250000)⟩, ⟨157, true, (26661/250000)⟩, ⟨256, true, (124499/1000000)⟩, ⟨139, true, (111519/500000)⟩, ⟨568, true, (22633/62500)⟩, ⟨129, true, (163383/500000)⟩, ⟨235, true, (420593/1000000)⟩, ⟨48, true, (207887/500000)⟩, ⟨78, true, (190103/500000)⟩, ⟨57, true, (128493/1000000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨27, false, (57147/100000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 24, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [27, 1, 48, 52, 6, 51], ⟨56, true, (128897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [27, 12, 49, 0, 59, 14, 47], ⟨236, true, (127759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [28, 33, 17, 18, 60, 15, 48], ⟨237, true, (235103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [28, 42, 47, 0, 15, 13, 35], ⟨179, true, (34483/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [25, 34, 40, 43, 2, 13, 46], ⟨267, true, (101183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 13, 38, 40, 57, 4, 55], ⟨67, true, (49467/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [26, 14, 39, 41, 20, 57, 11], ⟨78, true, (19017/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [27, 15, 40, 42, 8, 18, 14], ⟨678, true, (170289/1000000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (170289/1000000)⟩, ⟨78, true, (19017/50000)⟩, ⟨67, true, (49467/500000)⟩, ⟨267, true, (101183/1000000)⟩, ⟨179, true, (34483/250000)⟩, ⟨237, true, (235103/1000000)⟩, ⟨236, true, (127759/1000000)⟩, ⟨56, true, (128897/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 36, [64, 7, 17], ⟨25, true, (86599/250000)⟩⟩, ⟨.polynomial 38, [61, 57, 10], ⟨48, true, (104027/250000)⟩⟩, ⟨.polynomial 51, [7, 54, 49], ⟨235, true, (421103/1000000)⟩⟩, ⟨.polynomial 41, [54, 53, 14], ⟨129, true, (326779/1000000)⟩⟩, ⟨.polynomial 42, [14, 43, 4], ⟨568, true, (362239/1000000)⟩⟩, ⟨.polynomial 6, [4, 52, 68, 57, 38], ⟨57, true, (128497/1000000)⟩⟩, ⟨.polynomial 10, [59, 46, 2, 18, 36], ⟨149, true, (16763/100000)⟩⟩, ⟨.polynomial 20, [32, 15, 20, 50, 66, 48, 34], ⟨47, true, (16019/125000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (16019/125000)⟩, ⟨149, true, (16763/100000)⟩, ⟨57, true, (128497/1000000)⟩, ⟨568, true, (362239/1000000)⟩, ⟨129, true, (326779/1000000)⟩, ⟨235, true, (421103/1000000)⟩, ⟨48, true, (104027/250000)⟩, ⟨25, true, (86599/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [0, 2, 51], ⟨45, true, (349649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [35, 12, 11, 73, 66, 5, 13], ⟨169, true, (8799/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 60, 65, 74, 73, 7, 56], ⟨356, true, (74481/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 0, 18, 72, 9, 59, 53], ⟨468, true, (115141/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [47, 0, 68, 72, 3, 71], ⟨56, true, (64449/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [47, 8, 69, 0, 79, 10, 67], ⟨236, true, (127813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [48, 53, 15, 8, 80, 11, 68], ⟨237, true, (117687/500000)⟩⟩, ⟨.polynomial 38, [75, 71, 3], ⟨48, true, (208141/500000)⟩⟩]
def state50 : List Endpoint := [⟨48, true, (208141/500000)⟩, ⟨237, true, (117687/500000)⟩, ⟨236, true, (127813/1000000)⟩, ⟨56, true, (64449/500000)⟩, ⟨468, true, (115141/500000)⟩, ⟨356, true, (74481/200000)⟩, ⟨169, true, (8799/62500)⟩, ⟨45, true, (349649/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨48, true, (208141/500000)⟩, ⟨237, true, (117687/500000)⟩, ⟨236, true, (127813/1000000)⟩, ⟨169, true, (8799/62500)⟩, ⟨149, true, (16763/100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 6, 9, 47, 48, 54, 56, 57, 59, 61, 63, 64, 65, 66, 67, 68, 70, 72, 74, 75, 76, 78, 81, 82] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [1, 17, 12], ⟨235, true, (210687/500000)⟩⟩, ⟨.polynomial 39, [3, 17, 12], ⟨123, true, (313813/1000000)⟩⟩, ⟨.polynomial 41, [18, 17, 5], ⟨129, true, (5106/15625)⟩⟩, ⟨.polynomial 43, [1, 7, 0, 17, 8], ⟨139, true, (223099/1000000)⟩⟩, ⟨.polynomial 47, [2, 11, 0, 21, 1, 16, 10], ⟨157, true, (106673/1000000)⟩⟩, ⟨.polynomial 32, [15, 14, 0], ⟨145, true, (292673/1000000)⟩⟩, ⟨.polynomial 61, [0], ⟨134, false, (707327/1000000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (707327/1000000)⟩, ⟨145, true, (292673/1000000)⟩, ⟨157, true, (106673/1000000)⟩, ⟨139, true, (223099/1000000)⟩, ⟨129, true, (5106/15625)⟩, ⟨123, true, (313813/1000000)⟩, ⟨235, true, (210687/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-208141/500000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-210687/500000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-5106/15625),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((707327/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6]), (-1,[1])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (208141/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((208141/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (210687/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((210687/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (5106/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((5106/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (707327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((707327/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124873/1000000),(267733/500000)), ((15997/125000),(103573/250000)), ((13717/25000),(870883/1000000)), ((270457/500000),(845139/1000000)), ((270457/500000),(870883/1000000)), ((270457/500000),(85157/100000)), ((154139/1000000),(103573/250000)), ((10893/50000),(550311/1000000)), ((240769/500000),(389549/500000)), ((633321/1000000),(867847/1000000)), ((90503/125000),1), ((62433/500000),(87099/200000)), ((244327/1000000),(31657/55000)), ((387679/500000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(455121/1000000)), ((544879/1000000),(220/251)), ((531981/1000000),(427859/500000)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(64149/100000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((357557/500000),1), ((31/251),(460213/1000000)), ((8513/40000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(531981/1000000)⟩, ⟨0,11,false,(460213/1000000)⟩, ⟨1,10,true,(708457/1000000)⟩, ⟨2,1,false,(455121/1000000)⟩, ⟨2,2,true,(544879/1000000)⟩, ⟨3,12,true,(8513/40000)⟩, ⟨4,10,true,(357557/500000)⟩, ⟨5,3,false,(427859/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(455121/1000000)), ((544879/1000000),(220/251)), ((531981/1000000),(427859/500000)), ((23343/55000),(220/251)), ((529671/1000000),(85987/100000)), ((15787/125000),(109499/250000)), ((43301/200000),(125973/200000)), ((188057/500000),(156699/200000)), ((623539/1000000),(220/251)), ((357557/500000),1), ((31/251),(460213/1000000)), ((8513/40000),(31657/55000)), ((374989/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(85987/100000)⟩, ⟨6,13,true,(374989/500000)⟩, ⟨7,6,true,(15787/125000)⟩, ⟨8,6,false,(8557/15625)⟩, ⟨8,7,false,(125973/200000)⟩, ⟨9,9,true,(623539/1000000)⟩, ⟨10,6,false,(109499/250000)⟩, ⟨11,8,false,(156699/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((126423/1000000),(109499/250000)), ((544879/1000000),(218247/250000)), ((531981/1000000),(427859/500000)), ((23343/55000),(218247/250000)), ((531981/1000000),(429563/500000)), ((15787/125000),(109499/250000)), ((43301/200000),(297751/500000)), ((50517/125000),(156699/200000)), ((623539/1000000),(220/251)), ((357557/500000),1), ((31/251),(460213/1000000)), ((8513/40000),(31657/55000)), ((374989/500000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(297751/500000)⟩, ⟨13,8,true,(50517/125000)⟩, ⟨14,5,true,(531981/1000000)⟩, ⟨15,2,false,(218247/250000)⟩, ⟨16,4,false,(218247/250000)⟩, ⟨17,5,false,(429563/500000)⟩, ⟨18,1,true,(126423/1000000)⟩, ⟨19,1,false,(109499/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12457/100000),(269767/500000)), ((126607/1000000),(109499/250000)), ((544879/1000000),(218247/250000)), ((531981/1000000),(427859/500000)), ((531981/1000000),(218247/250000)), ((532211/1000000),(429563/500000)), ((126423/1000000),(109499/250000)), ((43301/200000),(570561/1000000)), ((227571/500000),(156699/200000)), ((623539/1000000),(220/251)), ((357557/500000),1), ((31/251),(460213/1000000)), ((8513/40000),(31657/55000)), ((374989/500000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(126423/1000000)⟩, ⟨20,4,true,(531981/1000000)⟩, ⟨21,5,true,(532211/1000000)⟩, ⟨22,8,true,(227571/500000)⟩, ⟨23,7,false,(570561/1000000)⟩, ⟨24,0,true,(12457/100000)⟩, ⟨25,1,true,(126607/1000000)⟩, ⟨26,0,false,(269767/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12457/100000),(269767/500000)), ((126607/1000000),(109499/250000)), ((547981/1000000),(436399/500000)), ((539787/1000000),(427859/500000)), ((531981/1000000),(218247/250000)), ((532211/1000000),(429563/500000)), ((126423/1000000),(109499/250000)), ((43301/200000),(570561/1000000)), ((227571/500000),(156699/200000)), ((623539/1000000),(220/251)), ((9031/12500),1), ((124601/1000000),(109859/250000)), ((229033/1000000),(31657/55000)), ((374989/500000),1)]
def cutGroup4 : List Cut := [⟨0,3,true,(539787/1000000)⟩, ⟨0,11,false,(109859/250000)⟩, ⟨1,10,true,(718429/1000000)⟩, ⟨27,11,true,(124601/1000000)⟩, ⟨2,2,true,(547981/1000000)⟩, ⟨3,12,true,(229033/1000000)⟩, ⟨4,2,false,(436399/500000)⟩, ⟨4,10,true,(9031/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12457/100000),(269767/500000)), ((126607/1000000),(109499/250000)), ((547981/1000000),(436399/500000)), ((539787/1000000),(851777/1000000)), ((531981/1000000),(218247/250000)), ((532211/1000000),(42779/50000)), ((143181/1000000),(211749/500000)), ((217573/1000000),(570561/1000000)), ((227571/500000),(156699/200000)), ((628659/1000000),(220/251)), ((9031/12500),1), ((124601/1000000),(109859/250000)), ((229033/1000000),(31657/55000)), ((190367/250000),1)]
def cutGroup5 : List Cut := [⟨5,3,false,(851777/1000000)⟩, ⟨6,5,false,(42779/50000)⟩, ⟨6,13,true,(190367/250000)⟩, ⟨7,6,true,(127221/1000000)⟩, ⟨9,9,true,(628659/1000000)⟩, ⟨28,7,true,(217573/1000000)⟩, ⟨29,6,true,(143181/1000000)⟩, ⟨10,6,false,(211749/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15579/125000),(269767/500000)), ((126607/1000000),(109499/250000)), ((547981/1000000),(872103/1000000)), ((539787/1000000),(851777/1000000)), ((531981/1000000),(872103/1000000)), ((539787/1000000),(42779/50000)), ((143181/1000000),(211749/500000)), ((217573/1000000),(570561/1000000)), ((474449/1000000),(155993/200000)), ((628659/1000000),(220/251)), ((9031/12500),1), ((15579/125000),(109859/250000)), ((229033/1000000),(31657/55000)), ((190367/250000),1)]
def cutGroup6 : List Cut := [⟨11,8,false,(155993/200000)⟩, ⟨13,8,true,(474449/1000000)⟩, ⟨14,5,true,(539787/1000000)⟩, ⟨30,4,false,(436399/500000)⟩, ⟨31,0,true,(15579/125000)⟩, ⟨32,11,true,(15579/125000)⟩, ⟨15,2,false,(872103/1000000)⟩, ⟨16,4,false,(872103/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124859/1000000),(267733/500000)), ((63653/500000),(211749/500000)), ((547981/1000000),(872103/1000000)), ((539787/1000000),(851777/1000000)), ((539787/1000000),(872103/1000000)), ((539787/1000000),(427691/500000)), ((143181/1000000),(211749/500000)), ((217573/1000000),(550971/1000000)), ((474449/1000000),(155993/200000)), ((628659/1000000),(220/251)), ((9031/12500),1), ((15579/125000),(109859/250000)), ((229033/1000000),(31657/55000)), ((190367/250000),1)]
def cutGroup7 : List Cut := [⟨17,5,false,(427691/500000)⟩, ⟨18,1,true,(63633/500000)⟩, ⟨19,1,false,(211749/500000)⟩, ⟨20,4,true,(539787/1000000)⟩, ⟨23,7,false,(550971/1000000)⟩, ⟨24,0,true,(124859/1000000)⟩, ⟨25,1,true,(63653/500000)⟩, ⟨26,0,false,(267733/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124859/1000000),(267733/500000)), ((63653/500000),(211749/500000)), ((13717/25000),(436031/500000)), ((270457/500000),(851777/1000000)), ((539787/1000000),(872103/1000000)), ((539787/1000000),(427691/500000)), ((143181/1000000),(211749/500000)), ((217573/1000000),(550971/1000000)), ((474449/1000000),(155993/200000)), ((628659/1000000),(220/251)), ((90503/125000),1), ((62433/500000),(87099/200000)), ((244327/1000000),(31657/55000)), ((190367/250000),1)]
def cutGroup8 : List Cut := [⟨0,3,true,(270457/500000)⟩, ⟨0,11,false,(87099/200000)⟩, ⟨1,10,true,(361341/500000)⟩, ⟨27,11,true,(62433/500000)⟩, ⟨2,2,true,(13717/25000)⟩, ⟨3,12,true,(244327/1000000)⟩, ⟨4,2,false,(436031/500000)⟩, ⟨4,10,true,(90503/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124859/1000000),(267733/500000)), ((63653/500000),(211749/500000)), ((13717/25000),(436031/500000)), ((270457/500000),(845139/1000000)), ((539787/1000000),(872103/1000000)), ((539787/1000000),(425929/500000)), ((154139/1000000),(103573/250000)), ((10893/50000),(550971/1000000)), ((474449/1000000),(155993/200000)), ((633321/1000000),(867847/1000000)), ((90503/125000),1), ((62433/500000),(87099/200000)), ((244327/1000000),(31657/55000)), ((387679/500000),1)]
def cutGroup9 : List Cut := [⟨5,3,false,(845139/1000000)⟩, ⟨6,5,false,(425929/500000)⟩, ⟨6,13,true,(387679/500000)⟩, ⟨33,9,false,(867847/1000000)⟩, ⟨9,9,true,(633321/1000000)⟩, ⟨28,7,true,(10893/50000)⟩, ⟨29,6,true,(154139/1000000)⟩, ⟨10,6,false,(103573/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124873/1000000),(267733/500000)), ((63653/500000),(211749/500000)), ((13717/25000),(870883/1000000)), ((270457/500000),(845139/1000000)), ((539787/1000000),(870883/1000000)), ((270457/500000),(85157/100000)), ((154139/1000000),(103573/250000)), ((10893/50000),(550971/1000000)), ((240769/500000),(389549/500000)), ((633321/1000000),(867847/1000000)), ((90503/125000),1), ((62433/500000),(87099/200000)), ((244327/1000000),(31657/55000)), ((387679/500000),1)]
def cutGroup10 : List Cut := [⟨11,8,false,(389549/500000)⟩, ⟨13,8,true,(240769/500000)⟩, ⟨14,5,true,(270457/500000)⟩, ⟨30,4,false,(436031/500000)⟩, ⟨31,0,true,(124873/1000000)⟩, ⟨15,2,false,(870883/1000000)⟩, ⟨16,4,false,(870883/1000000)⟩, ⟨17,5,false,(85157/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨18,1,true,(15997/125000)⟩, ⟨19,1,false,(103573/250000)⟩, ⟨20,4,true,(270457/500000)⟩, ⟨23,7,false,(550311/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-77884577027/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-59494601959/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-68074130991/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-258291543/50000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-18644295501/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-65057142387/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((63289992879/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((9397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-727158709949/11000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-28576720839/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((357861533/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2606502021/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨135, false, (870883/1000000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨245, false, (162165013667/250000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨34, false, (805154951259/1000000000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨25, false, (329390478203/500000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨23, false, (198900719831/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (21377115729/125000000000)⟩, ⟨134, true, (270457/500000)⟩, ⟨345, true, (129117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87834986333/250000000000)⟩, ⟨249, true, (51191533769/171875000000)⟩, ⟨124, true, (270457/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51338445649/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51338445649/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (229543/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((229543/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (156639/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((156639/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (870883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((870883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (151701431879/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((151701431879/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (80311119787/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((80311119787/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (404544057593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((404544057593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (106343373293/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((106343373293/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (162165013667/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((162165013667/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (63263731399/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((63263731399/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (742907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((742907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (627859679073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((627859679073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875133096181/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875133096181/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (720273/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((720273/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (9174086410751/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((9174086410751/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (870883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((870883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (805154951259/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((805154951259/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (688403668951/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((688403668951/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (329390478203/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((329390478203/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (165940261629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((165940261629/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (198900719831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((198900719831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (27103335369/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-27103335369/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (64961110587/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-64961110587/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (21377115729/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-21377115729/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (270457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-270457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (129117/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-129117/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87834986333/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87834986333/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (51191533769/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-51191533769/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (270457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-270457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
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
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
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
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 67, 42], ⟨34, true, (44627/125000)⟩⟩, ⟨.polynomial 1, [2, 30, 28], ⟨157, false, (136543/500000)⟩⟩, ⟨.polynomial 2, [73, 63, 72, 66, 17], ⟨15, true, (54249/500000)⟩⟩, ⟨.polynomial 3, [71, 62, 70, 68, 17], ⟨56, true, (125631/1000000)⟩⟩, ⟨.polynomial 4, [79, 40, 75, 59, 15], ⟨38, true, (98519/1000000)⟩⟩, ⟨.polynomial 5, [62, 46, 60, 48, 17], ⟨138, true, (121447/1000000)⟩⟩, ⟨.polynomial 6, [60, 33, 59, 35, 7], ⟨247, true, (33219/200000)⟩⟩, ⟨.polynomial 7, [51, 34, 50, 36, 8], ⟨347, true, (33933/250000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (33933/250000)⟩, ⟨247, true, (33219/200000)⟩, ⟨138, true, (121447/1000000)⟩, ⟨38, true, (98519/1000000)⟩, ⟨56, true, (125631/1000000)⟩, ⟨15, true, (54249/500000)⟩, ⟨157, false, (136543/500000)⟩, ⟨34, true, (44627/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 45, 79, 58, 19], ⟨57, true, (121803/1000000)⟩⟩, ⟨.polynomial 9, [80, 34, 6, 44, 13], ⟨59, true, (108869/1000000)⟩⟩, ⟨.polynomial 10, [61, 47, 60, 49, 8], ⟨235, true, (304251/1000000)⟩⟩, ⟨.polynomial 11, [81, 36, 72, 50, 13], ⟨15, true, (22133/200000)⟩⟩, ⟨.polynomial 12, [65, 46, 60, 55, 22], ⟨146, true, (19879/125000)⟩⟩, ⟨.polynomial 13, [70, 38, 59, 52, 19], ⟨139, true, (220621/1000000)⟩⟩, ⟨.polynomial 14, [67, 39, 60, 45, 20], ⟨149, true, (159561/1000000)⟩⟩, ⟨.polynomial 15, [10, 43, 80, 56, 29], ⟨358, true, (12791/125000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (12791/125000)⟩, ⟨149, true, (159561/1000000)⟩, ⟨139, true, (220621/1000000)⟩, ⟨146, true, (19879/125000)⟩, ⟨15, true, (22133/200000)⟩, ⟨235, true, (304251/1000000)⟩, ⟨59, true, (108869/1000000)⟩, ⟨57, true, (121803/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [50, 81, 49, 4, 10, 12, 32], ⟨168, true, (12931/125000)⟩⟩, ⟨.polynomial 17, [56, 62, 42, 73, 52, 65, 19], ⟨256, true, (77/625)⟩⟩, ⟨.polynomial 18, [43, 73, 4, 67, 53, 65, 22], ⟨289, true, (21249/125000)⟩⟩, ⟨.polynomial 19, [86, 0, 78, 71, 85, 64, 37], ⟨468, true, (17341/125000)⟩⟩, ⟨.polynomial 20, [9, 47, 57, 73, 70, 63, 21], ⟨237, true, (140393/500000)⟩⟩, ⟨.polynomial 21, [59, 48, 45, 64, 58, 8, 22], ⟨367, true, (198311/1000000)⟩⟩, ⟨.polynomial 22, [61, 89, 10, 64, 92, 52, 38], ⟨146, true, (168999/1000000)⟩⟩, ⟨.polynomial 23, [11, 49, 85, 52, 88, 50, 23], ⟨47, true, (122691/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (122691/1000000)⟩, ⟨146, true, (168999/1000000)⟩, ⟨367, true, (198311/1000000)⟩, ⟨237, true, (140393/500000)⟩, ⟨468, true, (17341/125000)⟩, ⟨289, true, (21249/125000)⟩, ⟨256, true, (77/625)⟩, ⟨168, true, (12931/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 46, 9, 74, 70, 53, 31], ⟨157, true, (14073/125000)⟩⟩, ⟨.polynomial 25, [94, 85, 3], ⟨37, true, (384311/1000000)⟩⟩, ⟨.polynomial 26, [2, 17, 55], ⟨45, true, (168747/500000)⟩⟩, ⟨.polynomial 27, [94, 86, 7], ⟨48, true, (40591/125000)⟩⟩, ⟨.polynomial 28, [91, 87, 11], ⟨18, true, (36181/125000)⟩⟩, ⟨.polynomial 29, [8, 79, 66], ⟨235, true, (233393/500000)⟩⟩, ⟨.polynomial 30, [23, 80, 59], ⟨245, true, (70419/200000)⟩⟩, ⟨.polynomial 31, [60, 58, 6], ⟨145, true, (37323/125000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (37323/125000)⟩, ⟨245, true, (70419/200000)⟩, ⟨235, true, (233393/500000)⟩, ⟨18, true, (36181/125000)⟩, ⟨48, true, (40591/125000)⟩, ⟨45, true, (168747/500000)⟩, ⟨37, true, (384311/1000000)⟩, ⟨157, true, (14073/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [2, 41], ⟨234, true, (21351/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [52, 15, 29, 105, 94, 79, 58], ⟨169, true, (12847/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [52, 79, 92, 106, 33, 1, 74], ⟨346, true, (13871/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 80, 93, 107, 106, 5, 70], ⟨356, true, (390971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [54, 81, 94, 108, 27, 86, 58], ⟨567, true, (1967/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 2, 104, 106, 25, 76, 5], ⟨156, true, (911/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 2, 34, 107, 10, 79, 66], ⟨468, true, (197031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [55, 3, 35, 108, 104, 23], ⟨568, true, (326323/1000000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (326323/1000000)⟩, ⟨468, true, (197031/1000000)⟩, ⟨156, true, (911/5000)⟩, ⟨567, true, (1967/20000)⟩, ⟨356, true, (390971/1000000)⟩, ⟨346, true, (13871/62500)⟩, ⟨169, true, (12847/100000)⟩, ⟨234, true, (21351/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (326323/1000000)⟩, ⟨468, true, (197031/1000000)⟩, ⟨156, true, (911/5000)⟩, ⟨567, true, (1967/20000)⟩, ⟨356, true, (390971/1000000)⟩, ⟨169, true, (12847/100000)⟩, ⟨234, true, (21351/125000)⟩, ⟨245, true, (70419/200000)⟩, ⟨235, true, (233393/500000)⟩, ⟨18, true, (36181/125000)⟩, ⟨48, true, (40591/125000)⟩, ⟨45, true, (168747/500000)⟩, ⟨37, true, (384311/1000000)⟩, ⟨47, true, (122691/1000000)⟩, ⟨146, true, (168999/1000000)⟩, ⟨367, true, (198311/1000000)⟩, ⟨237, true, (140393/500000)⟩, ⟨256, true, (77/625)⟩, ⟨168, true, (12931/125000)⟩, ⟨358, true, (12791/125000)⟩, ⟨149, true, (159561/1000000)⟩, ⟨139, true, (220621/1000000)⟩, ⟨59, true, (108869/1000000)⟩, ⟨57, true, (121803/1000000)⟩, ⟨347, true, (33933/250000)⟩, ⟨247, true, (33219/200000)⟩, ⟨138, true, (121447/1000000)⟩, ⟨157, false, (136543/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨135, false, (870883/1000000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨245, false, (162165013667/250000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨34, false, (805154951259/1000000000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨25, false, (329390478203/500000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨23, false, (198900719831/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨345, true, (129117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 72, 74, 75, 77, 79, 80, 81, 83, 84, 85, 86, 88, 90, 93, 95, 98, 99, 101, 103, 105, 107, 109, 110, 111, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [44, 59, 23, 12, 10, 62, 54], ⟨478, true, (23549/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [43, 2, 73, 77, 12, 76], ⟨56, true, (2081/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [44, 3, 74, 78, 46, 66, 21], ⟨356, false, (616107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 3, 75, 1, 85, 11, 73], ⟨236, true, (66361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [43, 63, 72, 20, 53, 51], ⟨27, false, (271821/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [44, 64, 73, 21, 71, 26, 57], ⟨179, true, (6613/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [44, 63, 73, 2, 31, 30, 59], ⟨467, true, (55013/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [41, 9, 74, 24, 77, 26, 33], ⟨368, true, (24611/250000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (24611/250000)⟩, ⟨467, true, (55013/500000)⟩, ⟨179, true, (6613/50000)⟩, ⟨27, false, (271821/500000)⟩, ⟨236, true, (66361/500000)⟩, ⟨356, false, (616107/1000000)⟩, ⟨56, true, (2081/15625)⟩, ⟨478, true, (23549/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 13, 73, 75, 14, 71, 69], ⟨346, true, (248213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 12, 24, 68, 88, 7], ⟨57, true, (130887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 13, 25, 69, 70, 12], ⟨157, true, (114033/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [42, 61, 67, 70, 7, 28, 76], ⟨267, true, (51689/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 1, 65, 67, 88, 10, 86], ⟨67, true, (5057/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [42, 2, 66, 68, 20, 82], ⟨247, true, (90451/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [43, 3, 67, 69, 50, 48], ⟨127, false, (167189/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 4, 68, 70, 16, 15, 33], ⟨678, true, (85921/500000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (85921/500000)⟩, ⟨127, false, (167189/250000)⟩, ⟨247, true, (90451/500000)⟩, ⟨67, true, (5057/50000)⟩, ⟨267, true, (51689/500000)⟩, ⟨157, true, (114033/1000000)⟩, ⟨57, true, (130887/1000000)⟩, ⟨346, true, (248213/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [29, 6, 71], ⟨45, true, (173289/500000)⟩⟩, ⟨.polynomial 34, [93, 89, 18], ⟨48, true, (383031/1000000)⟩⟩, ⟨.polynomial 35, [14, 85, 75], ⟨123, true, (159361/500000)⟩⟩, ⟨.polynomial 36, [5, 87, 74], ⟨245, true, (183451/500000)⟩⟩, ⟨.polynomial 37, [87, 85, 25], ⟨129, true, (31447/100000)⟩⟩, ⟨.polynomial 1, [76, 74, 10], ⟨145, true, (300033/1000000)⟩⟩, ⟨.polynomial 38, [77, 15, 25], ⟨456, true, (4709/15625)⟩⟩, ⟨.polynomial 39, [26, 74, 7], ⟨568, true, (45399/125000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (45399/125000)⟩, ⟨456, true, (4709/15625)⟩, ⟨145, true, (300033/1000000)⟩, ⟨129, true, (31447/100000)⟩, ⟨245, true, (183451/500000)⟩, ⟨123, true, (159361/500000)⟩, ⟨48, true, (383031/1000000)⟩, ⟨45, true, (173289/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [103, 97, 102, 46, 67], ⟨15, true, (113807/1000000)⟩⟩, ⟨.polynomial 3, [8, 97, 101, 100, 67], ⟨56, true, (134357/1000000)⟩⟩, ⟨.polynomial 4, [108, 45, 105, 96, 65], ⟨38, true, (99687/1000000)⟩⟩, ⟨.polynomial 5, [8, 89, 97, 90, 67], ⟨138, true, (127331/1000000)⟩⟩, ⟨.polynomial 6, [8, 81, 97, 83, 57], ⟨247, true, (91951/500000)⟩⟩, ⟨.polynomial 9, [108, 81, 4, 87, 61], ⟨59, true, (11057/100000)⟩⟩, ⟨.polynomial 40, [109, 33, 4, 89, 27], ⟨57, true, (26213/200000)⟩⟩, ⟨.polynomial 41, [12, 51, 10, 94, 67], ⟨139, true, (6493/25000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (6493/25000)⟩, ⟨57, true, (26213/200000)⟩, ⟨59, true, (11057/100000)⟩, ⟨247, true, (91951/500000)⟩, ⟨138, true, (127331/1000000)⟩, ⟨38, true, (99687/1000000)⟩, ⟨56, true, (134357/1000000)⟩, ⟨15, true, (113807/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨139, true, (6493/25000)⟩, ⟨57, true, (26213/200000)⟩, ⟨59, true, (11057/100000)⟩, ⟨247, true, (91951/500000)⟩, ⟨138, true, (127331/1000000)⟩, ⟨38, true, (99687/1000000)⟩, ⟨56, true, (134357/1000000)⟩, ⟨15, true, (113807/1000000)⟩, ⟨568, true, (45399/125000)⟩, ⟨456, true, (4709/15625)⟩, ⟨145, true, (300033/1000000)⟩, ⟨129, true, (31447/100000)⟩, ⟨48, true, (383031/1000000)⟩, ⟨127, false, (167189/250000)⟩, ⟨67, true, (5057/50000)⟩, ⟨267, true, (51689/500000)⟩, ⟨346, true, (248213/1000000)⟩, ⟨368, true, (24611/250000)⟩, ⟨179, true, (6613/50000)⟩, ⟨27, false, (271821/500000)⟩, ⟨236, true, (66361/500000)⟩, ⟨478, true, (23549/200000)⟩, ⟨567, true, (1967/20000)⟩, ⟨356, true, (390971/1000000)⟩, ⟨235, true, (233393/500000)⟩, ⟨18, true, (36181/125000)⟩, ⟨146, true, (168999/1000000)⟩, ⟨347, true, (33933/250000)⟩, ⟨157, false, (136543/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨135, false, (870883/1000000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨245, false, (162165013667/250000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨34, false, (805154951259/1000000000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨345, true, (129117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 19, 20, 23, 24, 26, 27, 28, 31, 35, 36, 40, 41, 46, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [67, 51, 11, 10, 35], ⟨149, true, (180119/1000000)⟩⟩, ⟨.polynomial 15, [6, 54, 74, 62, 44], ⟨358, true, (102479/1000000)⟩⟩, ⟨.polynomial 16, [58, 75, 19, 9, 6, 8, 47], ⟨168, true, (106619/1000000)⟩⟩, ⟨.polynomial 17, [62, 67, 54, 23, 60, 68, 34], ⟨256, true, (64277/500000)⟩⟩, ⟨.polynomial 20, [28, 56, 62, 71, 70, 66, 34], ⟨237, true, (19607/62500)⟩⟩, ⟨.polynomial 21, [28, 57, 27, 67, 63, 31, 35], ⟨367, true, (57329/250000)⟩⟩, ⟨.polynomial 22, [65, 80, 13, 22, 82, 15, 51], ⟨146, true, (23359/125000)⟩⟩, ⟨.polynomial 23, [14, 28, 32, 61, 80, 59, 36], ⟨47, true, (63829/500000)⟩⟩]
def state9 : List Endpoint := [⟨47, true, (63829/500000)⟩, ⟨146, true, (23359/125000)⟩, ⟨367, true, (57329/250000)⟩, ⟨237, true, (19607/62500)⟩, ⟨256, true, (64277/500000)⟩, ⟨168, true, (106619/1000000)⟩, ⟨358, true, (102479/1000000)⟩, ⟨149, true, (180119/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [75, 57, 7, 74, 19, 62, 44], ⟨157, true, (4761/40000)⟩⟩, ⟨.polynomial 25, [84, 23, 3], ⟨37, true, (13233/31250)⟩⟩, ⟨.polynomial 26, [2, 11, 64], ⟨45, true, (351723/1000000)⟩⟩, ⟨.polynomial 28, [83, 81, 8], ⟨18, true, (292619/1000000)⟩⟩, ⟨.polynomial 29, [7, 78, 70], ⟨235, true, (7808/15625)⟩⟩, ⟨.polynomial 30, [16, 79, 67], ⟨245, true, (184951/500000)⟩⟩, ⟨.polynomial 42, [72, 8, 36], ⟨356, true, (210333/500000)⟩⟩, ⟨.polynomial 31, [69, 67, 6], ⟨145, true, (12201/40000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (12201/40000)⟩, ⟨356, true, (210333/500000)⟩, ⟨245, true, (184951/500000)⟩, ⟨235, true, (7808/15625)⟩, ⟨18, true, (292619/1000000)⟩, ⟨45, true, (351723/1000000)⟩, ⟨37, true, (13233/31250)⟩, ⟨157, true, (4761/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [3, 54], ⟨234, true, (22857/125000)⟩⟩, ⟨.polynomial 43, [1], ⟨134, false, (27799/40000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [37, 33, 32, 96, 89, 29, 36], ⟨169, true, (70459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 83, 88, 97, 20, 85, 68], ⟨567, true, (10007/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 36, 94, 95, 27, 79, 4], ⟨156, true, (2317/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 6, 27, 96, 33, 82, 74], ⟨468, true, (116547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [67, 80, 23, 12, 34, 83, 75], ⟨478, true, (123971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 1, 93, 97, 12, 96], ⟨56, true, (135021/1000000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (135021/1000000)⟩, ⟨478, true, (123971/1000000)⟩, ⟨468, true, (116547/500000)⟩, ⟨156, true, (2317/12500)⟩, ⟨567, true, (10007/100000)⟩, ⟨169, true, (70459/500000)⟩, ⟨134, false, (27799/40000)⟩, ⟨234, true, (22857/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 2, 94, 98, 69, 87, 22], ⟨356, false, (77011/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 33, 95, 1, 105, 12, 93], ⟨236, true, (136221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [66, 84, 92, 21, 37, 26, 77], ⟨179, true, (28319/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [66, 83, 92, 1, 30, 54, 79], ⟨467, true, (28161/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [63, 7, 93, 24, 96, 26, 32], ⟨368, true, (99593/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [63, 10, 93, 94, 12, 91, 89], ⟨346, true, (256199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 10, 24, 88, 107, 6], ⟨57, true, (66553/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [63, 80, 86, 89, 5, 27, 95], ⟨267, true, (26173/250000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (26173/250000)⟩, ⟨57, true, (66553/500000)⟩, ⟨346, true, (256199/1000000)⟩, ⟨368, true, (99593/1000000)⟩, ⟨467, true, (28161/250000)⟩, ⟨179, true, (28319/200000)⟩, ⟨236, true, (136221/1000000)⟩, ⟨356, false, (77011/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 23, 84, 86, 106, 8, 104], ⟨67, true, (12689/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [63, 24, 85, 87, 19, 100], ⟨247, true, (184509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [64, 25, 86, 88, 12, 42, 31], ⟨678, true, (38277/200000)⟩⟩, ⟨.polynomial 33, [27, 4, 89], ⟨45, true, (88441/250000)⟩⟩, ⟨.polynomial 34, [110, 106, 14], ⟨48, true, (209547/500000)⟩⟩, ⟨.polynomial 35, [11, 102, 93], ⟨123, true, (322221/1000000)⟩⟩, ⟨.polynomial 36, [4, 104, 92], ⟨245, true, (370509/1000000)⟩⟩, ⟨.polynomial 37, [104, 103, 20], ⟨129, true, (163459/500000)⟩⟩]
def state13 : List Endpoint := [⟨129, true, (163459/500000)⟩, ⟨245, true, (370509/1000000)⟩, ⟨123, true, (322221/1000000)⟩, ⟨48, true, (209547/500000)⟩, ⟨45, true, (88441/250000)⟩, ⟨678, true, (38277/200000)⟩, ⟨247, true, (184509/1000000)⟩, ⟨67, true, (12689/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨129, true, (163459/500000)⟩, ⟨245, true, (370509/1000000)⟩, ⟨123, true, (322221/1000000)⟩, ⟨48, true, (209547/500000)⟩, ⟨45, true, (88441/250000)⟩, ⟨678, true, (38277/200000)⟩, ⟨67, true, (12689/125000)⟩, ⟨267, true, (26173/250000)⟩, ⟨346, true, (256199/1000000)⟩, ⟨368, true, (99593/1000000)⟩, ⟨467, true, (28161/250000)⟩, ⟨179, true, (28319/200000)⟩, ⟨236, true, (136221/1000000)⟩, ⟨356, false, (77011/125000)⟩, ⟨478, true, (123971/1000000)⟩, ⟨156, true, (2317/12500)⟩, ⟨567, true, (10007/100000)⟩, ⟨134, false, (27799/40000)⟩, ⟨145, true, (12201/40000)⟩, ⟨235, true, (7808/15625)⟩, ⟨18, true, (292619/1000000)⟩, ⟨146, true, (23359/125000)⟩, ⟨367, true, (57329/250000)⟩, ⟨358, true, (102479/1000000)⟩, ⟨149, true, (180119/1000000)⟩, ⟨59, true, (11057/100000)⟩, ⟨127, false, (167189/250000)⟩, ⟨27, false, (271821/500000)⟩, ⟨347, true, (33933/250000)⟩, ⟨157, false, (136543/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨135, false, (870883/1000000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨34, false, (805154951259/1000000000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨345, true, (129117/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 24, 27, 28, 33, 34, 38, 39, 42, 53, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [58, 22, 16], ⟨356, true, (211193/500000)⟩⟩, ⟨.polynomial 38, [55, 11, 17], ⟨456, true, (152857/500000)⟩⟩, ⟨.polynomial 39, [18, 52, 7], ⟨568, true, (76891/200000)⟩⟩, ⟨.polynomial 2, [79, 73, 78, 28, 47], ⟨15, true, (14297/125000)⟩⟩, ⟨.polynomial 3, [8, 73, 77, 76, 47], ⟨56, true, (33821/250000)⟩⟩, ⟨.polynomial 4, [84, 28, 81, 73, 45], ⟨38, true, (49853/500000)⟩⟩, ⟨.polynomial 5, [8, 67, 74, 68, 47], ⟨138, true, (127849/1000000)⟩⟩, ⟨.polynomial 6, [8, 59, 74, 61, 38], ⟨247, true, (23079/125000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (23079/125000)⟩, ⟨138, true, (127849/1000000)⟩, ⟨38, true, (49853/500000)⟩, ⟨56, true, (33821/250000)⟩, ⟨15, true, (14297/125000)⟩, ⟨568, true, (76891/200000)⟩, ⟨456, true, (152857/500000)⟩, ⟨356, true, (211193/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 9, [84, 59, 4, 65, 42], ⟨59, true, (3461/31250)⟩⟩, ⟨.polynomial 40, [85, 25, 4, 67, 22], ⟨57, true, (66573/500000)⟩⟩, ⟨.polynomial 41, [12, 34, 10, 72, 48], ⟨139, true, (138039/500000)⟩⟩, ⟨.polynomial 14, [78, 62, 11, 29, 47], ⟨149, true, (93401/500000)⟩⟩, ⟨.polynomial 15, [6, 65, 84, 73, 55], ⟨358, true, (102481/1000000)⟩⟩, ⟨.polynomial 16, [69, 85, 22, 9, 6, 8, 58], ⟨168, true, (107051/1000000)⟩⟩, ⟨.polynomial 45, [2, 88, 3, 87, 74, 85, 31], ⟨69, true, (96713/1000000)⟩⟩, ⟨.polynomial 17, [74, 79, 66, 27, 72, 80, 47], ⟨256, true, (5161/40000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (5161/40000)⟩, ⟨69, true, (96713/1000000)⟩, ⟨168, true, (107051/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨149, true, (93401/500000)⟩, ⟨139, true, (138039/500000)⟩, ⟨57, true, (66573/500000)⟩, ⟨59, true, (3461/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [35, 68, 74, 83, 82, 78, 47], ⟨237, true, (160191/500000)⟩⟩, ⟨.polynomial 21, [16, 69, 33, 79, 75, 38, 48], ⟨367, true, (241327/1000000)⟩⟩, ⟨.polynomial 22, [77, 91, 14, 26, 93, 16, 63], ⟨146, true, (189473/1000000)⟩⟩, ⟨.polynomial 23, [15, 33, 39, 73, 91, 71, 49], ⟨47, true, (64483/500000)⟩⟩, ⟨.polynomial 24, [87, 69, 8, 86, 20, 74, 49], ⟨249, true, (359157/1000000)⟩⟩, ⟨.polynomial 24, [88, 70, 9, 87, 21, 75, 58], ⟨157, true, (15153/125000)⟩⟩, ⟨.polynomial 25, [96, 28, 4], ⟨37, true, (435839/1000000)⟩⟩, ⟨.polynomial 26, [3, 13, 77], ⟨45, true, (44389/125000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (44389/125000)⟩, ⟨37, true, (435839/1000000)⟩, ⟨157, true, (15153/125000)⟩, ⟨249, true, (359157/1000000)⟩, ⟨47, true, (64483/500000)⟩, ⟨146, true, (189473/1000000)⟩, ⟨367, true, (241327/1000000)⟩, ⟨237, true, (160191/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [95, 93, 10], ⟨18, true, (293051/1000000)⟩⟩, ⟨.polynomial 29, [8, 91, 83], ⟨235, true, (253191/500000)⟩⟩, ⟨.polynomial 30, [18, 92, 80], ⟨245, true, (46329/125000)⟩⟩, ⟨.polynomial 46, [11, 92, 42], ⟨125, true, (81477/200000)⟩⟩, ⟨.polynomial 42, [86, 10, 44], ⟨356, true, (434397/1000000)⟩⟩, ⟨.polynomial 31, [83, 81, 7], ⟨145, true, (38403/125000)⟩⟩, ⟨.polynomial 43, [0], ⟨134, false, (86597/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [58, 38, 37, 108, 101, 31, 42], ⟨169, true, (144991/1000000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (144991/1000000)⟩, ⟨134, false, (86597/125000)⟩, ⟨145, true, (38403/125000)⟩, ⟨356, true, (434397/1000000)⟩, ⟨125, true, (81477/200000)⟩, ⟨245, true, (46329/125000)⟩, ⟨235, true, (253191/500000)⟩, ⟨18, true, (293051/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 96, 17, 109, 22, 98, 81], ⟨567, true, (100457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 41, 106, 107, 29, 92, 3], ⟨156, true, (186051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 5, 29, 108, 37, 95, 87], ⟨468, true, (51131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [80, 93, 25, 12, 38, 96, 88], ⟨478, true, (63911/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [79, 1, 105, 109, 12, 108], ⟨56, true, (67729/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [80, 2, 106, 110, 82, 100, 24], ⟨356, false, (616087/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 35, 107, 1, 117, 12, 106], ⟨236, true, (136929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [79, 97, 105, 22, 39, 28, 90], ⟨179, true, (145201/1000000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (145201/1000000)⟩, ⟨236, true, (136929/1000000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨56, true, (67729/500000)⟩, ⟨478, true, (63911/500000)⟩, ⟨468, true, (51131/200000)⟩, ⟨156, true, (186051/1000000)⟩, ⟨567, true, (100457/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨179, true, (145201/1000000)⟩, ⟨236, true, (136929/1000000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨56, true, (67729/500000)⟩, ⟨478, true, (63911/500000)⟩, ⟨468, true, (51131/200000)⟩, ⟨156, true, (186051/1000000)⟩, ⟨567, true, (100457/1000000)⟩, ⟨169, true, (144991/1000000)⟩, ⟨134, false, (86597/125000)⟩, ⟨145, true, (38403/125000)⟩, ⟨125, true, (81477/200000)⟩, ⟨245, true, (46329/125000)⟩, ⟨235, true, (253191/500000)⟩, ⟨18, true, (293051/1000000)⟩, ⟨157, true, (15153/125000)⟩, ⟨249, true, (359157/1000000)⟩, ⟨47, true, (64483/500000)⟩, ⟨146, true, (189473/1000000)⟩, ⟨367, true, (241327/1000000)⟩, ⟨256, true, (5161/40000)⟩, ⟨168, true, (107051/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨149, true, (93401/500000)⟩, ⟨59, true, (3461/31250)⟩, ⟨247, true, (23079/125000)⟩, ⟨138, true, (127849/1000000)⟩, ⟨15, true, (14297/125000)⟩, ⟨568, true, (76891/200000)⟩, ⟨129, true, (163459/500000)⟩, ⟨123, true, (322221/1000000)⟩, ⟨127, false, (167189/250000)⟩, ⟨27, false, (271821/500000)⟩, ⟨347, true, (33933/250000)⟩, ⟨157, false, (136543/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨135, false, (870883/1000000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨34, false, (805154951259/1000000000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 26, 27, 28, 31, 32, 33, 36, 37, 40, 42, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [44, 61, 69, 1, 25, 33, 57], ⟨467, true, (112751/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [42, 7, 70, 21, 73, 23, 27], ⟨368, true, (6231/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [42, 10, 70, 71, 73, 18], ⟨246, true, (7587/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 10, 22, 66, 83, 6], ⟨57, true, (16701/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [6, 11, 23, 67, 83, 31, 79], ⟨17, true, (131701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [43, 59, 65, 68, 35, 16, 34], ⟨127, true, (335559/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [44, 60, 66, 69, 7, 26, 74], ⟨267, true, (104867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 22, 64, 66, 84, 10, 82], ⟨67, true, (127/1250)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (127/1250)⟩, ⟨267, true, (104867/1000000)⟩, ⟨127, true, (335559/1000000)⟩, ⟨17, true, (131701/1000000)⟩, ⟨57, true, (16701/125000)⟩, ⟨246, true, (7587/50000)⟩, ⟨368, true, (6231/62500)⟩, ⟨467, true, (112751/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [44, 23, 65, 67, 20, 79], ⟨247, true, (184657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 24, 66, 68, 75, 31, 35], ⟨378, true, (5099/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [46, 25, 67, 69, 15, 38, 31], ⟨678, true, (101243/500000)⟩⟩, ⟨.polynomial 33, [28, 7, 70], ⟨45, true, (177787/500000)⟩⟩, ⟨.polynomial 34, [89, 85, 17], ⟨48, true, (88331/200000)⟩⟩, ⟨.polynomial 35, [14, 82, 74], ⟨123, true, (322929/1000000)⟩⟩, ⟨.polynomial 36, [5, 84, 73], ⟨245, true, (370657/1000000)⟩⟩, ⟨.polynomial 37, [84, 83, 23], ⟨129, true, (330991/1000000)⟩⟩]
def state20 : List Endpoint := [⟨129, true, (330991/1000000)⟩, ⟨245, true, (370657/1000000)⟩, ⟨123, true, (322929/1000000)⟩, ⟨48, true, (88331/200000)⟩, ⟨45, true, (177787/500000)⟩, ⟨678, true, (101243/500000)⟩, ⟨378, true, (5099/50000)⟩, ⟨247, true, (184657/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [79, 35, 23], ⟨356, true, (13587/31250)⟩⟩, ⟨.polynomial 38, [76, 16, 24], ⟨456, true, (9569/31250)⟩⟩, ⟨.polynomial 39, [25, 73, 7], ⟨568, true, (395943/1000000)⟩⟩, ⟨.polynomial 2, [99, 93, 98, 43, 68], ⟨15, true, (114437/1000000)⟩⟩, ⟨.polynomial 3, [8, 93, 97, 96, 68], ⟨56, true, (67759/500000)⟩⟩, ⟨.polynomial 5, [7, 87, 93, 88, 67], ⟨138, true, (63977/500000)⟩⟩, ⟨.polynomial 6, [7, 79, 93, 81, 58], ⟨247, true, (92331/500000)⟩⟩, ⟨.polynomial 9, [103, 79, 3, 85, 62], ⟨59, true, (27693/250000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (27693/250000)⟩, ⟨247, true, (92331/500000)⟩, ⟨138, true, (63977/500000)⟩, ⟨56, true, (67759/500000)⟩, ⟨15, true, (114437/1000000)⟩, ⟨568, true, (395943/1000000)⟩, ⟨456, true, (9569/31250)⟩, ⟨356, true, (13587/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [104, 31, 3, 87, 26], ⟨57, true, (66809/500000)⟩⟩, ⟨.polynomial 41, [11, 48, 9, 92, 68], ⟨139, true, (140677/500000)⟩⟩, ⟨.polynomial 14, [97, 82, 10, 36, 67], ⟨149, true, (37851/200000)⟩⟩, ⟨.polynomial 16, [88, 103, 25, 7, 5, 6, 77], ⟨168, true, (53561/500000)⟩⟩, ⟨.polynomial 45, [1, 106, 2, 105, 93, 103, 37], ⟨69, true, (98057/1000000)⟩⟩, ⟨.polynomial 17, [93, 97, 85, 30, 91, 98, 66], ⟨256, true, (129121/1000000)⟩⟩, ⟨.polynomial 47, [18, 28, 88, 108, 17, 13, 77], ⟨346, true, (269813/1000000)⟩⟩, ⟨.polynomial 20, [44, 88, 94, 102, 101, 98, 67], ⟨237, true, (321733/1000000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (321733/1000000)⟩, ⟨346, true, (269813/1000000)⟩, ⟨256, true, (129121/1000000)⟩, ⟨69, true, (98057/1000000)⟩, ⟨168, true, (53561/500000)⟩, ⟨149, true, (37851/200000)⟩, ⟨139, true, (140677/500000)⟩, ⟨57, true, (66809/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [15, 89, 39, 99, 95, 50, 68], ⟨367, true, (122411/500000)⟩⟩, ⟨.polynomial 22, [97, 110, 13, 2, 112, 15, 83], ⟨146, true, (95719/500000)⟩⟩, ⟨.polynomial 23, [14, 38, 48, 93, 110, 91, 69], ⟨47, true, (3239/25000)⟩⟩, ⟨.polynomial 24, [106, 89, 8, 105, 19, 94, 69], ⟨249, true, (18069/50000)⟩⟩, ⟨.polynomial 24, [107, 90, 9, 106, 20, 95, 78], ⟨157, true, (60987/500000)⟩⟩, ⟨.polynomial 25, [115, 29, 4], ⟨37, true, (219711/500000)⟩⟩, ⟨.polynomial 26, [3, 13, 97], ⟨45, true, (178089/500000)⟩⟩, ⟨.polynomial 28, [114, 112, 11], ⟨18, true, (146561/500000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (146561/500000)⟩, ⟨45, true, (178089/500000)⟩, ⟨37, true, (219711/500000)⟩, ⟨157, true, (60987/500000)⟩, ⟨249, true, (18069/50000)⟩, ⟨47, true, (3239/25000)⟩, ⟨146, true, (95719/500000)⟩, ⟨367, true, (122411/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨18, true, (146561/500000)⟩, ⟨45, true, (178089/500000)⟩, ⟨37, true, (219711/500000)⟩, ⟨157, true, (60987/500000)⟩, ⟨249, true, (18069/50000)⟩, ⟨47, true, (3239/25000)⟩, ⟨146, true, (95719/500000)⟩, ⟨367, true, (122411/500000)⟩, ⟨237, true, (321733/1000000)⟩, ⟨346, true, (269813/1000000)⟩, ⟨256, true, (129121/1000000)⟩, ⟨69, true, (98057/1000000)⟩, ⟨168, true, (53561/500000)⟩, ⟨149, true, (37851/200000)⟩, ⟨139, true, (140677/500000)⟩, ⟨57, true, (66809/500000)⟩, ⟨59, true, (27693/250000)⟩, ⟨247, true, (92331/500000)⟩, ⟨138, true, (63977/500000)⟩, ⟨56, true, (67759/500000)⟩, ⟨15, true, (114437/1000000)⟩, ⟨568, true, (395943/1000000)⟩, ⟨129, true, (330991/1000000)⟩, ⟨123, true, (322929/1000000)⟩, ⟨48, true, (88331/200000)⟩, ⟨378, true, (5099/50000)⟩, ⟨67, true, (127/1250)⟩, ⟨267, true, (104867/1000000)⟩, ⟨127, true, (335559/1000000)⟩, ⟨17, true, (131701/1000000)⟩, ⟨246, true, (7587/50000)⟩, ⟨179, true, (145201/1000000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨156, true, (186051/1000000)⟩, ⟨567, true, (100457/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨127, false, (167189/250000)⟩, ⟨27, false, (271821/500000)⟩, ⟨347, true, (33933/250000)⟩, ⟨157, false, (136543/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨34, false, (805154951259/1000000000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 30, 32, 33, 34, 35, 37, 40, 42, 46, 47, 62, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [8, 74, 67], ⟨235, true, (507733/1000000)⟩⟩, ⟨.polynomial 30, [18, 75, 64], ⟨245, true, (185331/500000)⟩⟩, ⟨.polynomial 46, [12, 75, 35], ⟨125, true, (102043/250000)⟩⟩, ⟨.polynomial 42, [70, 10, 37], ⟨356, true, (438279/1000000)⟩⟩, ⟨.polynomial 31, [67, 65, 7], ⟨145, true, (153987/500000)⟩⟩, ⟨.polynomial 43, [0], ⟨134, false, (346013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [63, 36, 87, 91, 35, 34, 67], ⟨167, true, (16979/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [44, 34, 33, 92, 85, 29, 38], ⟨169, true, (146407/1000000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (146407/1000000)⟩, ⟨167, true, (16979/125000)⟩, ⟨134, false, (346013/500000)⟩, ⟨145, true, (153987/500000)⟩, ⟨356, true, (438279/1000000)⟩, ⟨125, true, (102043/250000)⟩, ⟨245, true, (185331/500000)⟩, ⟨235, true, (507733/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 80, 19, 93, 23, 82, 66], ⟨567, true, (20109/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [64, 18, 90, 91, 29, 77, 4], ⟨156, true, (37237/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 6, 29, 92, 34, 80, 72], ⟨468, true, (268463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 78, 26, 13, 35, 81, 73], ⟨478, true, (16279/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 1, 89, 93, 13, 92], ⟨56, true, (33899/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 34, 90, 0, 100, 12, 89], ⟨236, true, (137073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 81, 88, 22, 36, 28, 74], ⟨179, true, (146371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [63, 80, 88, 1, 32, 53, 76], ⟨467, true, (28189/250000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (28189/250000)⟩, ⟨179, true, (146371/1000000)⟩, ⟨236, true, (137073/1000000)⟩, ⟨56, true, (33899/250000)⟩, ⟨478, true, (16279/125000)⟩, ⟨468, true, (268463/1000000)⟩, ⟨156, true, (37237/200000)⟩, ⟨567, true, (20109/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [52, 9, 43, 89, 92, 34, 41], ⟨368, true, (99729/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 9, 89, 90, 92, 21], ⟨246, true, (30423/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [50, 9, 25, 85, 102, 5], ⟨57, true, (4179/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [51, 10, 26, 86, 102, 39, 98], ⟨17, true, (131873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [63, 78, 84, 87, 43, 17, 42], ⟨127, true, (168389/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [64, 79, 85, 88, 7, 31, 93], ⟨267, true, (104903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 25, 83, 85, 103, 9, 101], ⟨67, true, (25407/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [64, 26, 84, 86, 21, 98], ⟨247, true, (184663/1000000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (184663/1000000)⟩, ⟨67, true, (25407/250000)⟩, ⟨267, true, (104903/1000000)⟩, ⟨127, true, (168389/500000)⟩, ⟨17, true, (131873/1000000)⟩, ⟨57, true, (4179/31250)⟩, ⟨246, true, (30423/200000)⟩, ⟨368, true, (99729/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [65, 27, 85, 87, 94, 59, 42], ⟨378, true, (102001/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [66, 28, 86, 88, 14, 46, 37], ⟨678, true, (13031/62500)⟩⟩, ⟨.polynomial 48, [108, 3, 33], ⟨37, true, (8789/20000)⟩⟩, ⟨.polynomial 33, [32, 8, 90], ⟨45, true, (5567/15625)⟩⟩, ⟨.polynomial 34, [109, 105, 17], ⟨48, true, (454463/1000000)⟩⟩, ⟨.polynomial 35, [15, 102, 94], ⟨123, true, (323073/1000000)⟩⟩, ⟨.polynomial 36, [6, 104, 93], ⟨245, true, (370663/1000000)⟩⟩, ⟨.polynomial 37, [104, 103, 23], ⟨129, true, (332407/1000000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (332407/1000000)⟩, ⟨245, true, (370663/1000000)⟩, ⟨123, true, (323073/1000000)⟩, ⟨48, true, (454463/1000000)⟩, ⟨45, true, (5567/15625)⟩, ⟨37, true, (8789/20000)⟩, ⟨678, true, (13031/62500)⟩, ⟨378, true, (102001/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨129, true, (332407/1000000)⟩, ⟨245, true, (370663/1000000)⟩, ⟨123, true, (323073/1000000)⟩, ⟨48, true, (454463/1000000)⟩, ⟨45, true, (5567/15625)⟩, ⟨37, true, (8789/20000)⟩, ⟨678, true, (13031/62500)⟩, ⟨378, true, (102001/1000000)⟩, ⟨67, true, (25407/250000)⟩, ⟨267, true, (104903/1000000)⟩, ⟨127, true, (168389/500000)⟩, ⟨17, true, (131873/1000000)⟩, ⟨246, true, (30423/200000)⟩, ⟨368, true, (99729/1000000)⟩, ⟨467, true, (28189/250000)⟩, ⟨179, true, (146371/1000000)⟩, ⟨236, true, (137073/1000000)⟩, ⟨478, true, (16279/125000)⟩, ⟨156, true, (37237/200000)⟩, ⟨567, true, (20109/200000)⟩, ⟨134, false, (346013/500000)⟩, ⟨145, true, (153987/500000)⟩, ⟨235, true, (507733/1000000)⟩, ⟨18, true, (146561/500000)⟩, ⟨146, true, (95719/500000)⟩, ⟨367, true, (122411/500000)⟩, ⟨149, true, (37851/200000)⟩, ⟨59, true, (27693/250000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨127, false, (167189/250000)⟩, ⟨27, false, (271821/500000)⟩, ⟨157, false, (136543/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨129, false, (151701431879/275000000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨39, false, (9174086410751/11000000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 23, 26, 27, 31, 32, 38, 39, 45, 48, 64, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [59, 25, 19], ⟨356, true, (438367/1000000)⟩⟩, ⟨.polynomial 38, [56, 15, 20], ⟨456, true, (306301/1000000)⟩⟩, ⟨.polynomial 39, [21, 53, 8], ⟨568, true, (402041/1000000)⟩⟩, ⟨.polynomial 2, [79, 73, 78, 30, 49], ⟨15, true, (28611/250000)⟩⟩, ⟨.polynomial 3, [8, 73, 77, 76, 49], ⟨56, true, (13561/100000)⟩⟩, ⟨.polynomial 5, [7, 67, 73, 68, 48], ⟨138, true, (5119/40000)⟩⟩, ⟨.polynomial 6, [7, 59, 73, 61, 40], ⟨247, true, (23083/125000)⟩⟩, ⟨.polynomial 40, [83, 26, 2, 66, 35], ⟨57, true, (133731/1000000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (133731/1000000)⟩, ⟨247, true, (23083/125000)⟩, ⟨138, true, (5119/40000)⟩, ⟨56, true, (13561/100000)⟩, ⟨15, true, (28611/250000)⟩, ⟨568, true, (402041/1000000)⟩, ⟨456, true, (306301/1000000)⟩, ⟨356, true, (438367/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [10, 34, 8, 71, 48], ⟨139, true, (283217/1000000)⟩⟩, ⟨.polynomial 14, [76, 61, 9, 30, 47], ⟨149, true, (190107/1000000)⟩⟩, ⟨.polynomial 16, [67, 82, 23, 6, 4, 5, 57], ⟨168, true, (13393/125000)⟩⟩, ⟨.polynomial 45, [1, 85, 2, 84, 72, 82, 31], ⟨69, true, (98529/1000000)⟩⟩, ⟨.polynomial 17, [72, 76, 64, 28, 70, 77, 47], ⟨256, true, (6457/50000)⟩⟩, ⟨.polynomial 47, [17, 26, 67, 87, 16, 12, 57], ⟨346, true, (69533/250000)⟩⟩, ⟨.polynomial 49, [18, 21, 68, 19, 17, 73, 58], ⟨347, true, (68261/500000)⟩⟩, ⟨.polynomial 20, [37, 68, 74, 82, 81, 78, 49], ⟨237, true, (322007/1000000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (322007/1000000)⟩, ⟨347, true, (68261/500000)⟩, ⟨346, true, (69533/250000)⟩, ⟨256, true, (6457/50000)⟩, ⟨69, true, (98529/1000000)⟩, ⟨168, true, (13393/125000)⟩, ⟨149, true, (190107/1000000)⟩, ⟨139, true, (283217/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [15, 69, 35, 79, 75, 40, 50], ⟨367, true, (246049/1000000)⟩⟩, ⟨.polynomial 22, [77, 90, 13, 3, 92, 15, 64], ⟨146, true, (48141/250000)⟩⟩, ⟨.polynomial 23, [14, 35, 41, 73, 90, 71, 51], ⟨47, true, (25981/200000)⟩⟩, ⟨.polynomial 24, [86, 69, 9, 85, 19, 74, 51], ⟨249, true, (45269/125000)⟩⟩, ⟨.polynomial 24, [87, 70, 10, 86, 20, 75, 59], ⟨157, true, (61117/500000)⟩⟩, ⟨.polynomial 25, [95, 29, 4], ⟨37, true, (440677/1000000)⟩⟩, ⟨.polynomial 26, [3, 14, 77], ⟨45, true, (89159/250000)⟩⟩, ⟨.polynomial 28, [94, 92, 12], ⟨18, true, (36643/125000)⟩⟩]
def state30 : List Endpoint := [⟨18, true, (36643/125000)⟩, ⟨45, true, (89159/250000)⟩, ⟨37, true, (440677/1000000)⟩, ⟨157, true, (61117/500000)⟩, ⟨249, true, (45269/125000)⟩, ⟨47, true, (25981/200000)⟩, ⟨146, true, (48141/250000)⟩, ⟨367, true, (246049/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 29, [8, 90, 83], ⟨235, true, (508007/1000000)⟩⟩, ⟨.polynomial 46, [12, 90, 43], ⟨125, true, (16333/40000)⟩⟩, ⟨.polynomial 42, [85, 9, 45], ⟨356, true, (219797/500000)⟩⟩, ⟨.polynomial 31, [82, 80, 6], ⟨145, true, (154117/500000)⟩⟩, ⟨.polynomial 43, [0], ⟨134, false, (345883/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [78, 41, 102, 106, 40, 39, 82], ⟨167, true, (2126/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [61, 39, 38, 107, 100, 30, 45], ⟨169, true, (36721/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 95, 19, 108, 23, 97, 81], ⟨567, true, (50283/500000)⟩⟩]
def state31 : List Endpoint := [⟨567, true, (50283/500000)⟩, ⟨169, true, (36721/250000)⟩, ⟨167, true, (2126/15625)⟩, ⟨134, false, (345883/500000)⟩, ⟨145, true, (154117/500000)⟩, ⟨356, true, (219797/500000)⟩, ⟨125, true, (16333/40000)⟩, ⟨235, true, (508007/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 5, 27, 106, 35, 94, 86], ⟨468, true, (55091/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [80, 92, 25, 11, 36, 95, 87], ⟨478, true, (131599/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [79, 1, 103, 107, 11, 106], ⟨56, true, (27131/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 32, 104, 0, 114, 10, 103], ⟨236, true, (68551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [78, 95, 102, 20, 36, 27, 88], ⟨179, true, (73391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [78, 94, 102, 1, 30, 22, 90], ⟨467, true, (14109/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [68, 8, 47, 103, 106, 32, 45], ⟨368, true, (99737/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 8, 103, 104, 106, 19], ⟨246, true, (30449/200000)⟩⟩]
def state32 : List Endpoint := [⟨246, true, (30449/200000)⟩, ⟨368, true, (99737/1000000)⟩, ⟨467, true, (14109/125000)⟩, ⟨179, true, (73391/500000)⟩, ⟨236, true, (68551/500000)⟩, ⟨56, true, (27131/200000)⟩, ⟨478, true, (131599/1000000)⟩, ⟨468, true, (55091/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨246, true, (30449/200000)⟩, ⟨368, true, (99737/1000000)⟩, ⟨467, true, (14109/125000)⟩, ⟨179, true, (73391/500000)⟩, ⟨236, true, (68551/500000)⟩, ⟨56, true, (27131/200000)⟩, ⟨478, true, (131599/1000000)⟩, ⟨468, true, (55091/200000)⟩, ⟨567, true, (50283/500000)⟩, ⟨169, true, (36721/250000)⟩, ⟨134, false, (345883/500000)⟩, ⟨145, true, (154117/500000)⟩, ⟨125, true, (16333/40000)⟩, ⟨235, true, (508007/1000000)⟩, ⟨18, true, (36643/125000)⟩, ⟨157, true, (61117/500000)⟩, ⟨47, true, (25981/200000)⟩, ⟨146, true, (48141/250000)⟩, ⟨367, true, (246049/1000000)⟩, ⟨256, true, (6457/50000)⟩, ⟨168, true, (13393/125000)⟩, ⟨149, true, (190107/1000000)⟩, ⟨247, true, (23083/125000)⟩, ⟨138, true, (5119/40000)⟩, ⟨15, true, (28611/250000)⟩, ⟨568, true, (402041/1000000)⟩, ⟨129, true, (332407/1000000)⟩, ⟨123, true, (323073/1000000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨127, false, (167189/250000)⟩, ⟨27, false, (271821/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨234, false, (627859679073/1000000000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 19, 21, 22, 23, 27, 29, 30, 33, 34, 36, 37, 40, 42, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [28, 8, 18, 56, 73, 5], ⟨57, true, (133761/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [29, 9, 19, 57, 73, 25, 69], ⟨17, true, (5277/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [37, 49, 55, 58, 29, 14, 28], ⟨127, true, (42139/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [38, 50, 56, 59, 7, 22, 64], ⟨267, true, (10491/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 19, 54, 56, 74, 9, 72], ⟨67, true, (2541/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [38, 20, 55, 57, 64, 34, 28], ⟨378, true, (20401/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 21, 56, 58, 13, 31, 26], ⟨678, true, (13231/62500)⟩⟩, ⟨.polynomial 48, [78, 2, 25], ⟨37, true, (440689/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (440689/1000000)⟩, ⟨678, true, (13231/62500)⟩, ⟨378, true, (20401/200000)⟩, ⟨67, true, (2541/25000)⟩, ⟨267, true, (10491/100000)⟩, ⟨127, true, (42139/125000)⟩, ⟨17, true, (5277/40000)⟩, ⟨57, true, (133761/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [24, 7, 60], ⟨45, true, (178333/500000)⟩⟩, ⟨.polynomial 34, [79, 75, 16], ⟨48, true, (92291/200000)⟩⟩, ⟨.polynomial 35, [14, 72, 64], ⟨123, true, (161551/500000)⟩⟩, ⟨.polynomial 37, [73, 72, 20], ⟨129, true, (83221/250000)⟩⟩, ⟨.polynomial 44, [68, 30, 20], ⟨356, true, (87923/200000)⟩⟩, ⟨.polynomial 38, [65, 15, 21], ⟨456, true, (153219/500000)⟩⟩, ⟨.polynomial 39, [22, 62, 7], ⟨568, true, (202631/500000)⟩⟩, ⟨.polynomial 3, [6, 81, 85, 84, 58], ⟨56, true, (135659/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (135659/1000000)⟩, ⟨568, true, (202631/500000)⟩, ⟨456, true, (153219/500000)⟩, ⟨356, true, (87923/200000)⟩, ⟨129, true, (83221/250000)⟩, ⟨123, true, (161551/500000)⟩, ⟨48, true, (92291/200000)⟩, ⟨45, true, (178333/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [5, 75, 81, 76, 57], ⟨138, true, (6399/50000)⟩⟩, ⟨.polynomial 40, [90, 25, 1, 73, 45], ⟨57, true, (66881/500000)⟩⟩, ⟨.polynomial 41, [7, 39, 6, 78, 56], ⟨139, true, (283851/1000000)⟩⟩, ⟨.polynomial 14, [83, 68, 7, 30, 55], ⟨149, true, (95199/500000)⟩⟩, ⟨.polynomial 16, [74, 89, 21, 44, 3, 4, 64], ⟨168, true, (107153/1000000)⟩⟩, ⟨.polynomial 45, [1, 92, 2, 91, 79, 89, 31], ⟨69, true, (9869/100000)⟩⟩, ⟨.polynomial 17, [79, 83, 71, 26, 77, 84, 56], ⟨256, true, (16143/125000)⟩⟩, ⟨.polynomial 47, [14, 24, 74, 94, 13, 10, 65], ⟨346, true, (282339/1000000)⟩⟩]
def state35 : List Endpoint := [⟨346, true, (282339/1000000)⟩, ⟨256, true, (16143/125000)⟩, ⟨69, true, (9869/100000)⟩, ⟨168, true, (107153/1000000)⟩, ⟨149, true, (95199/500000)⟩, ⟨139, true, (283851/1000000)⟩, ⟨57, true, (66881/500000)⟩, ⟨138, true, (6399/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [15, 18, 75, 16, 14, 80, 66], ⟨347, true, (137443/1000000)⟩⟩, ⟨.polynomial 20, [38, 75, 81, 89, 88, 85, 58], ⟨237, true, (322063/1000000)⟩⟩, ⟨.polynomial 21, [13, 76, 34, 86, 82, 43, 59], ⟨367, true, (49311/200000)⟩⟩, ⟨.polynomial 22, [84, 97, 51, 3, 99, 13, 71], ⟨146, true, (4829/25000)⟩⟩, ⟨.polynomial 23, [52, 34, 42, 80, 97, 78, 60], ⟨47, true, (65049/500000)⟩⟩, ⟨.polynomial 24, [93, 76, 9, 92, 17, 81, 66], ⟨157, true, (122323/1000000)⟩⟩, ⟨.polynomial 25, [101, 25, 3], ⟨37, true, (88239/200000)⟩⟩, ⟨.polynomial 26, [2, 13, 83], ⟨45, true, (17843/50000)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (17843/50000)⟩, ⟨37, true, (88239/200000)⟩, ⟨157, true, (122323/1000000)⟩, ⟨47, true, (65049/500000)⟩, ⟨146, true, (4829/25000)⟩, ⟨367, true, (49311/200000)⟩, ⟨237, true, (322063/1000000)⟩, ⟨347, true, (137443/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨45, true, (17843/50000)⟩, ⟨37, true, (88239/200000)⟩, ⟨157, true, (122323/1000000)⟩, ⟨47, true, (65049/500000)⟩, ⟨146, true, (4829/25000)⟩, ⟨367, true, (49311/200000)⟩, ⟨237, true, (322063/1000000)⟩, ⟨347, true, (137443/1000000)⟩, ⟨256, true, (16143/125000)⟩, ⟨69, true, (9869/100000)⟩, ⟨168, true, (107153/1000000)⟩, ⟨149, true, (95199/500000)⟩, ⟨139, true, (283851/1000000)⟩, ⟨57, true, (66881/500000)⟩, ⟨138, true, (6399/50000)⟩, ⟨56, true, (135659/1000000)⟩, ⟨568, true, (202631/500000)⟩, ⟨129, true, (83221/250000)⟩, ⟨48, true, (92291/200000)⟩, ⟨378, true, (20401/200000)⟩, ⟨67, true, (2541/25000)⟩, ⟨267, true, (10491/100000)⟩, ⟨127, true, (42139/125000)⟩, ⟨17, true, (5277/40000)⟩, ⟨246, true, (30449/200000)⟩, ⟨179, true, (73391/500000)⟩, ⟨567, true, (50283/500000)⟩, ⟨247, true, (23083/125000)⟩, ⟨15, true, (28611/250000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨358, true, (102481/1000000)⟩, ⟨127, false, (167189/250000)⟩, ⟨27, false, (271821/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨24, false, (165940261629/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 26, 27, 28, 29, 30, 32, 35, 40, 54, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [68, 66, 10], ⟨18, true, (293153/1000000)⟩⟩, ⟨.polynomial 29, [7, 64, 57], ⟨235, true, (508063/1000000)⟩⟩, ⟨.polynomial 42, [58, 7, 28], ⟨356, true, (440121/1000000)⟩⟩, ⟨.polynomial 31, [55, 53, 5], ⟨145, true, (308323/1000000)⟩⟩, ⟨.polynomial 43, [0], ⟨134, false, (691677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [51, 29, 75, 79, 28, 27, 55], ⟨167, true, (13613/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [38, 27, 26, 80, 73, 23, 31], ⟨169, true, (147049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [52, 68, 16, 81, 20, 70, 54], ⟨567, true, (100571/1000000)⟩⟩]
def state37 : List Endpoint := [⟨567, true, (100571/1000000)⟩, ⟨169, true, (147049/1000000)⟩, ⟨167, true, (13613/100000)⟩, ⟨134, false, (691677/1000000)⟩, ⟨145, true, (308323/1000000)⟩, ⟨356, true, (440121/1000000)⟩, ⟨235, true, (508063/1000000)⟩, ⟨18, true, (293153/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 5, 23, 79, 26, 67, 59], ⟨468, true, (279207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 65, 22, 10, 27, 68, 60], ⟨478, true, (66173/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [53, 1, 76, 80, 10, 79], ⟨56, true, (33921/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 27, 77, 0, 87, 9, 76], ⟨236, true, (34277/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [53, 68, 75, 18, 29, 24, 61], ⟨179, true, (146921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [53, 67, 75, 1, 40, 20, 63], ⟨467, true, (7063/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [45, 8, 35, 76, 79, 28, 33], ⟨368, true, (99739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [44, 7, 20, 71, 88, 4], ⟨57, true, (133771/1000000)⟩⟩]
def state38 : List Endpoint := [⟨57, true, (133771/1000000)⟩, ⟨368, true, (99739/1000000)⟩, ⟨467, true, (7063/62500)⟩, ⟨179, true, (146921/1000000)⟩, ⟨236, true, (34277/250000)⟩, ⟨56, true, (33921/250000)⟩, ⟨478, true, (66173/500000)⟩, ⟨468, true, (279207/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [52, 63, 69, 72, 4, 24, 77], ⟨267, true, (104911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 19, 67, 69, 87, 6, 85], ⟨67, true, (50823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [52, 20, 68, 70, 77, 48, 32], ⟨378, true, (51003/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 21, 69, 71, 10, 35, 29], ⟨678, true, (106693/500000)⟩⟩, ⟨.polynomial 48, [91, 2, 25], ⟨37, true, (441201/1000000)⟩⟩, ⟨.polynomial 33, [24, 5, 73], ⟨45, true, (356869/1000000)⟩⟩, ⟨.polynomial 34, [92, 88, 13], ⟨48, true, (465207/1000000)⟩⟩, ⟨.polynomial 35, [11, 85, 77], ⟨123, true, (80777/250000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (80777/250000)⟩, ⟨48, true, (465207/1000000)⟩, ⟨45, true, (356869/1000000)⟩, ⟨37, true, (441201/1000000)⟩, ⟨678, true, (106693/500000)⟩, ⟨378, true, (51003/500000)⟩, ⟨67, true, (50823/500000)⟩, ⟨267, true, (104911/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [86, 85, 17], ⟨129, true, (333049/1000000)⟩⟩, ⟨.polynomial 44, [81, 30, 17], ⟨356, true, (220063/500000)⟩⟩, ⟨.polynomial 38, [78, 12, 18], ⟨456, true, (306579/1000000)⟩⟩, ⟨.polynomial 39, [19, 75, 7], ⟨568, true, (406957/1000000)⟩⟩, ⟨.polynomial 3, [6, 94, 98, 97, 71], ⟨56, true, (27137/200000)⟩⟩, ⟨.polynomial 41, [5, 40, 4, 89, 68], ⟨139, true, (284067/1000000)⟩⟩, ⟨.polynomial 14, [94, 79, 5, 26, 67], ⟨149, true, (95249/500000)⟩⟩, ⟨.polynomial 16, [85, 100, 16, 59, 45, 2, 75], ⟨168, true, (107157/1000000)⟩⟩]
def state40 : List Endpoint := [⟨168, true, (107157/1000000)⟩, ⟨149, true, (95249/500000)⟩, ⟨139, true, (284067/1000000)⟩, ⟨56, true, (27137/200000)⟩, ⟨568, true, (406957/1000000)⟩, ⟨456, true, (306579/1000000)⟩, ⟨356, true, (220063/500000)⟩, ⟨129, true, (333049/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨168, true, (107157/1000000)⟩, ⟨149, true, (95249/500000)⟩, ⟨139, true, (284067/1000000)⟩, ⟨56, true, (27137/200000)⟩, ⟨568, true, (406957/1000000)⟩, ⟨456, true, (306579/1000000)⟩, ⟨356, true, (220063/500000)⟩, ⟨129, true, (333049/1000000)⟩, ⟨48, true, (465207/1000000)⟩, ⟨45, true, (356869/1000000)⟩, ⟨37, true, (441201/1000000)⟩, ⟨378, true, (51003/500000)⟩, ⟨67, true, (50823/500000)⟩, ⟨267, true, (104911/1000000)⟩, ⟨57, true, (133771/1000000)⟩, ⟨368, true, (99739/1000000)⟩, ⟨179, true, (146921/1000000)⟩, ⟨236, true, (34277/250000)⟩, ⟨478, true, (66173/500000)⟩, ⟨567, true, (100571/1000000)⟩, ⟨134, false, (691677/1000000)⟩, ⟨235, true, (508063/1000000)⟩, ⟨18, true, (293153/1000000)⟩, ⟨146, true, (4829/25000)⟩, ⟨247, true, (23083/125000)⟩, ⟨15, true, (28611/250000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨27, false, (271821/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (156639/250000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨123, false, (63263731399/100000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 24, 27, 30, 31, 36, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 45, [1, 64, 2, 63, 51, 61, 20], ⟨69, true, (19749/200000)⟩⟩, ⟨.polynomial 17, [51, 55, 43, 18, 49, 56, 31], ⟨256, true, (25829/200000)⟩⟩, ⟨.polynomial 47, [11, 17, 46, 66, 10, 8, 39], ⟨346, true, (284519/1000000)⟩⟩, ⟨.polynomial 49, [12, 14, 47, 13, 11, 52, 40], ⟨347, true, (431/3125)⟩⟩, ⟨.polynomial 20, [25, 47, 53, 61, 60, 57, 33], ⟨237, true, (161037/500000)⟩⟩, ⟨.polynomial 21, [11, 48, 24, 58, 54, 28, 34], ⟨367, true, (49357/200000)⟩⟩, ⟨.polynomial 22, [56, 69, 31, 3, 71, 11, 45], ⟨146, true, (48373/250000)⟩⟩, ⟨.polynomial 23, [32, 25, 29, 52, 69, 50, 35], ⟨47, true, (130203/1000000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (130203/1000000)⟩, ⟨146, true, (48373/250000)⟩, ⟨367, true, (49357/200000)⟩, ⟨237, true, (161037/500000)⟩, ⟨347, true, (431/3125)⟩, ⟨346, true, (284519/1000000)⟩, ⟨256, true, (25829/200000)⟩, ⟨69, true, (19749/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 24, [65, 49, 9, 64, 15, 53, 41], ⟨157, true, (122353/1000000)⟩⟩, ⟨.polynomial 25, [73, 21, 3], ⟨37, true, (441431/1000000)⟩⟩, ⟨.polynomial 26, [2, 24, 55], ⟨45, true, (178487/500000)⟩⟩, ⟨.polynomial 28, [72, 70, 11], ⟨18, true, (293157/1000000)⟩⟩, ⟨.polynomial 29, [7, 68, 61], ⟨235, true, (254037/500000)⟩⟩, ⟨.polynomial 42, [62, 7, 32], ⟨356, true, (110089/250000)⟩⟩, ⟨.polynomial 31, [59, 57, 5], ⟨145, true, (308353/1000000)⟩⟩, ⟨.polynomial 43, [0], ⟨134, false, (691647/1000000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (691647/1000000)⟩, ⟨145, true, (308353/1000000)⟩, ⟨356, true, (110089/250000)⟩, ⟨235, true, (254037/500000)⟩, ⟨18, true, (293157/1000000)⟩, ⟨45, true, (178487/500000)⟩, ⟨37, true, (441431/1000000)⟩, ⟨157, true, (122353/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [43, 29, 28, 83, 76, 23, 32], ⟨169, true, (73553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 71, 16, 84, 31, 73, 58], ⟨567, true, (100573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 4, 21, 82, 26, 70, 62], ⟨468, true, (281203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 68, 33, 9, 27, 71, 63], ⟨478, true, (132747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [58, 1, 79, 83, 9, 82], ⟨56, true, (135699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 25, 80, 0, 90, 8, 79], ⟨236, true, (137109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [58, 71, 78, 17, 29, 24, 64], ⟨179, true, (18371/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 70, 78, 1, 47, 19, 66], ⟨467, true, (56539/500000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (56539/500000)⟩, ⟨179, true, (18371/125000)⟩, ⟨236, true, (137109/1000000)⟩, ⟨56, true, (135699/1000000)⟩, ⟨478, true, (132747/1000000)⟩, ⟨468, true, (281203/1000000)⟩, ⟨567, true, (100573/1000000)⟩, ⟨169, true, (73553/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨467, true, (56539/500000)⟩, ⟨179, true, (18371/125000)⟩, ⟨236, true, (137109/1000000)⟩, ⟨56, true, (135699/1000000)⟩, ⟨478, true, (132747/1000000)⟩, ⟨468, true, (281203/1000000)⟩, ⟨567, true, (100573/1000000)⟩, ⟨169, true, (73553/500000)⟩, ⟨134, false, (691647/1000000)⟩, ⟨145, true, (308353/1000000)⟩, ⟨235, true, (254037/500000)⟩, ⟨18, true, (293157/1000000)⟩, ⟨157, true, (122353/1000000)⟩, ⟨47, true, (130203/1000000)⟩, ⟨146, true, (48373/250000)⟩, ⟨367, true, (49357/200000)⟩, ⟨256, true, (25829/200000)⟩, ⟨149, true, (95249/500000)⟩, ⟨368, true, (99739/1000000)⟩, ⟨15, true, (28611/250000)⟩, ⟨356, false, (616087/1000000)⟩, ⟨27, false, (271821/500000)⟩, ⟨158, false, (51338445649/62500000000)⟩, ⟨145, false, (229543/500000)⟩, ⟨359, false, (156639/250000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨124, false, (106343373293/125000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨58, false, (875133096181/1000000000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27103335369/50000000000)⟩, ⟨349, true, (64961110587/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 22, 25, 39, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [20, 6, 15, 41, 58, 3], ⟨57, true, (8361/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [25, 34, 39, 42, 3, 17, 47], ⟨267, true, (6557/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 14, 37, 39, 57, 5, 55], ⟨67, true, (101649/1000000)⟩⟩, ⟨.polynomial 33, [16, 2, 40], ⟨45, true, (356979/1000000)⟩⟩, ⟨.polynomial 34, [59, 55, 9], ⟨48, true, (467203/1000000)⟩⟩, ⟨.polynomial 35, [7, 52, 44], ⟨123, true, (323109/1000000)⟩⟩, ⟨.polynomial 37, [53, 52, 13], ⟨129, true, (166553/500000)⟩⟩, ⟨.polynomial 44, [48, 22, 13], ⟨356, true, (220179/500000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (220179/500000)⟩, ⟨129, true, (166553/500000)⟩, ⟨123, true, (323109/1000000)⟩, ⟨48, true, (467203/1000000)⟩, ⟨45, true, (356979/1000000)⟩, ⟨67, true, (101649/1000000)⟩, ⟨267, true, (6557/62500)⟩, ⟨57, true, (8361/62500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [45, 8, 14], ⟨456, true, (306651/1000000)⟩⟩, ⟨.polynomial 3, [5, 60, 64, 63, 39], ⟨56, true, (1357/10000)⟩⟩, ⟨.polynomial 41, [4, 27, 3, 55, 37], ⟨139, true, (142071/500000)⟩⟩, ⟨.polynomial 14, [60, 45, 4, 20, 36], ⟨149, true, (190533/1000000)⟩⟩, ⟨.polynomial 45, [0, 68, 1, 67, 55, 65, 20], ⟨69, true, (24691/250000)⟩⟩, ⟨.polynomial 47, [9, 31, 49, 69, 8, 5, 42], ⟨346, true, (285659/1000000)⟩⟩, ⟨.polynomial 20, [24, 49, 55, 63, 62, 59, 37], ⟨237, true, (80519/250000)⟩⟩, ⟨.polynomial 21, [7, 50, 21, 60, 56, 29, 38], ⟨367, true, (123451/500000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (123451/500000)⟩, ⟨237, true, (80519/250000)⟩, ⟨346, true, (285659/1000000)⟩, ⟨69, true, (24691/250000)⟩, ⟨149, true, (190533/1000000)⟩, ⟨139, true, (142071/500000)⟩, ⟨56, true, (1357/10000)⟩, ⟨456, true, (306651/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 22, [58, 71, 35, 2, 73, 7, 47], ⟨146, true, (38733/200000)⟩⟩, ⟨.polynomial 23, [36, 21, 28, 54, 71, 52, 39], ⟨47, true, (6513/50000)⟩⟩, ⟨.polynomial 24, [67, 51, 6, 66, 11, 55, 44], ⟨157, true, (30591/250000)⟩⟩, ⟨.polynomial 26, [1, 18, 56], ⟨45, true, (89259/250000)⟩⟩, ⟨.polynomial 29, [5, 68, 61], ⟨235, true, (127019/250000)⟩⟩, ⟨.polynomial 42, [62, 5, 27], ⟨356, true, (17619/40000)⟩⟩, ⟨.polynomial 31, [59, 57, 3], ⟨145, true, (77091/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [44, 21, 20, 82, 75, 16, 24], ⟨169, true, (73563/500000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (73563/500000)⟩, ⟨145, true, (77091/250000)⟩, ⟨356, true, (17619/40000)⟩, ⟨235, true, (127019/250000)⟩, ⟨45, true, (89259/250000)⟩, ⟨157, true, (30591/250000)⟩, ⟨47, true, (6513/50000)⟩, ⟨146, true, (38733/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨169, true, (73563/500000)⟩, ⟨145, true, (77091/250000)⟩, ⟨356, true, (17619/40000)⟩, ⟨235, true, (127019/250000)⟩, ⟨45, true, (89259/250000)⟩, ⟨157, true, (30591/250000)⟩, ⟨146, true, (38733/200000)⟩, ⟨367, true, (123451/500000)⟩, ⟨237, true, (80519/250000)⟩, ⟨69, true, (24691/250000)⟩, ⟨139, true, (142071/500000)⟩, ⟨56, true, (1357/10000)⟩, ⟨129, true, (166553/500000)⟩, ⟨48, true, (467203/1000000)⟩, ⟨267, true, (6557/62500)⟩, ⟨57, true, (8361/62500)⟩, ⟨27, false, (271821/500000)⟩, ⟨145, false, (229543/500000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨235, false, (742907/1000000)⟩, ⟨48, false, (720273/1000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨29, false, (688403668951/1375000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (270457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 22, 23, 45, 47, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [23, 33, 9, 45, 15, 35, 24], ⟨567, true, (50287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [23, 3, 12, 44, 14, 32, 28], ⟨468, true, (35283/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [23, 0, 40, 44, 6, 43], ⟨56, true, (135707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [23, 33, 38, 11, 15, 13, 28], ⟨179, true, (29397/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 9, 30, 32, 46, 1, 44], ⟨67, true, (101651/1000000)⟩⟩, ⟨.polynomial 34, [47, 43, 3], ⟨48, true, (58533/125000)⟩⟩, ⟨.polynomial 37, [40, 39, 6], ⟨129, true, (166563/500000)⟩⟩, ⟨.polynomial 44, [37, 14, 6], ⟨356, true, (110119/250000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (110119/250000)⟩, ⟨129, true, (166563/500000)⟩, ⟨48, true, (58533/125000)⟩, ⟨67, true, (101651/1000000)⟩, ⟨179, true, (29397/200000)⟩, ⟨56, true, (135707/1000000)⟩, ⟨468, true, (35283/125000)⟩, ⟨567, true, (50287/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 14, [44, 33, 1, 9, 26], ⟨149, true, (38109/200000)⟩⟩, ⟨.polynomial 20, [12, 35, 39, 45, 44, 41, 26], ⟨237, true, (322077/1000000)⟩⟩, ⟨.polynomial 21, [2, 36, 9, 42, 40, 16, 27], ⟨367, true, (123481/500000)⟩⟩, ⟨.polynomial 24, [47, 35, 2, 46, 4, 39, 30], ⟨157, true, (122367/1000000)⟩⟩, ⟨.polynomial 29, [2, 47, 42], ⟨235, true, (508077/1000000)⟩⟩, ⟨.polynomial 42, [43, 2, 12], ⟨356, true, (55067/125000)⟩⟩, ⟨.polynomial 31, [42, 40, 2], ⟨145, true, (308367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [31, 29, 10, 60, 54, 8, 11], ⟨169, true, (73567/500000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (73567/500000)⟩, ⟨145, true, (308367/1000000)⟩, ⟨356, true, (55067/125000)⟩, ⟨235, true, (508077/1000000)⟩, ⟨157, true, (122367/1000000)⟩, ⟨367, true, (123481/500000)⟩, ⟨237, true, (322077/1000000)⟩, ⟨149, true, (38109/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨169, true, (73567/500000)⟩, ⟨145, true, (308367/1000000)⟩, ⟨356, true, (55067/125000)⟩, ⟨235, true, (508077/1000000)⟩, ⟨48, true, (58533/125000)⟩, ⟨56, true, (135707/1000000)⟩, ⟨125, false, (80311119787/100000000000)⟩, ⟨249, false, (404544057593/500000000000)⟩, ⟨35, false, (870883/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (270457/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 10, 13, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 62, 63] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [8, 2, 5, 25, 4, 16, 12], ⟨468, true, (282827/1000000)⟩⟩, ⟨.polynomial 34, [25, 23, 0], ⟨48, true, (468827/1000000)⟩⟩, ⟨.polynomial 37, [20, 19, 2], ⟨129, true, (166567/500000)⟩⟩, ⟨.polynomial 14, [23, 13, 0, 4, 9], ⟨149, true, (190549/1000000)⟩⟩, ⟨.polynomial 24, [24, 13, 0, 23, 1, 17, 11], ⟨157, true, (122369/1000000)⟩⟩, ⟨.polynomial 31, [18, 16, 0], ⟨145, true, (308369/1000000)⟩⟩, ⟨.polynomial 43, [0], ⟨134, false, (691631/1000000)⟩⟩]
def state49 : List Endpoint := [⟨134, false, (691631/1000000)⟩, ⟨145, true, (308369/1000000)⟩, ⟨157, true, (122369/1000000)⟩, ⟨149, true, (190549/1000000)⟩, ⟨129, true, (166567/500000)⟩, ⟨48, true, (468827/1000000)⟩, ⟨468, true, (282827/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-468827/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-508077/1000000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-166567/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((691631/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[7]), (-1,[0])]
def factor30 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (468827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((468827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (508077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((508077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (166567/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((166567/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (691631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((691631/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨359, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32511/250000),(245943/500000)), ((67229/500000),(341499/1000000)), ((642119/1000000),(13266/15625)), ((119439/200000),(373017/500000)), ((119439/200000),(13266/15625)), ((119439/200000),(410853/500000)), ((1649/10000),(357217/1000000)), ((111463/500000),(245943/500000)), ((543847/1000000),(735637/1000000)), ((688741/1000000),(410947/500000)), ((828981/1000000),1), ((32511/250000),(27779/100000)), ((40927/125000),(55259/100000)), ((429973/500000),1)]

def box0 : Box := [((125183/1000000),(265603/500000)), ((12803/100000),(181403/500000)), ((13717/25000),(870883/1000000)), ((593693/1000000),(845139/1000000)), ((270457/500000),(870883/1000000)), ((270457/500000),(85157/100000)), ((154139/1000000),(103573/250000)), ((10893/50000),(550311/1000000)), ((240769/500000),(389549/500000)), ((633321/1000000),(867847/1000000)), ((181383/250000),1), ((125193/1000000),(47039/125000)), ((244327/1000000),(31657/55000)), ((387679/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125183/1000000)⟩, ⟨1,1,true,(12803/100000)⟩, ⟨2,0,false,(265603/500000)⟩, ⟨3,3,true,(593693/1000000)⟩, ⟨3,11,false,(47039/125000)⟩, ⟨4,10,true,(181383/250000)⟩, ⟨5,11,true,(125193/1000000)⟩, ⟨6,1,false,(181403/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125183/1000000),(265603/500000)), ((12803/100000),(181403/500000)), ((636107/1000000),(108853/125000)), ((593693/1000000),(777851/1000000)), ((270457/500000),(870883/1000000)), ((270457/500000),(417397/500000)), ((154139/1000000),(103573/250000)), ((10893/50000),(550311/1000000)), ((240769/500000),(389549/500000)), ((633321/1000000),(417397/500000)), ((200013/250000),1), ((125193/1000000),(47039/125000)), ((6159/20000),(31657/55000)), ((405019/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(636107/1000000)⟩, ⟨7,12,true,(6159/20000)⟩, ⟨8,2,false,(108853/125000)⟩, ⟨8,10,true,(200013/250000)⟩, ⟨9,3,false,(777851/1000000)⟩, ⟨10,5,false,(417397/500000)⟩, ⟨10,13,true,(405019/500000)⟩, ⟨11,9,false,(417397/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125183/1000000),(265603/500000)), ((12803/100000),(181403/500000)), ((636107/1000000),(108853/125000)), ((593693/1000000),(777851/1000000)), ((270457/500000),(870883/1000000)), ((593693/1000000),(417397/500000)), ((31007/200000),(392549/1000000)), ((27273/125000),(535027/1000000)), ((61657/125000),(388937/500000)), ((659329/1000000),(417397/500000)), ((200013/250000),1), ((125193/1000000),(47039/125000)), ((6159/20000),(31657/55000)), ((405019/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(659329/1000000)⟩, ⟨13,7,true,(27273/125000)⟩, ⟨14,6,true,(31007/200000)⟩, ⟨15,6,false,(392549/1000000)⟩, ⟨16,8,false,(388937/500000)⟩, ⟨17,7,false,(535027/1000000)⟩, ⟨18,8,true,(61657/125000)⟩, ⟨19,5,true,(593693/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((16019/125000),(265603/500000)), ((4119/31250),(181403/500000)), ((636107/1000000),(428753/500000)), ((593693/1000000),(777851/1000000)), ((593693/1000000),(428753/500000)), ((593693/1000000),(830773/1000000)), ((31007/200000),(392549/1000000)), ((27273/125000),(535027/1000000)), ((61657/125000),(388937/500000)), ((659329/1000000),(417397/500000)), ((200013/250000),1), ((125193/1000000),(47039/125000)), ((6159/20000),(31657/55000)), ((405019/500000),1)]
def cutGroup3 : List Cut := [⟨20,4,false,(108853/125000)⟩, ⟨21,0,true,(62601/500000)⟩, ⟨22,2,false,(428753/500000)⟩, ⟨23,4,false,(428753/500000)⟩, ⟨24,5,false,(830773/1000000)⟩, ⟨25,1,true,(4119/31250)⟩, ⟨26,4,true,(593693/1000000)⟩, ⟨0,0,true,(16019/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((16019/125000),(505411/1000000)), ((132361/1000000),(349429/1000000)), ((320219/500000),(428753/500000)), ((29701/50000),(777851/1000000)), ((593693/1000000),(428753/500000)), ((593693/1000000),(830773/1000000)), ((31007/200000),(392549/1000000)), ((27273/125000),(535027/1000000)), ((61657/125000),(388937/500000)), ((659329/1000000),(417397/500000)), ((200013/250000),1), ((513/4000),(9657/31250)), ((160991/500000),(31657/55000)), ((405019/500000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(132361/1000000)⟩, ⟨2,0,false,(505411/1000000)⟩, ⟨3,3,true,(29701/50000)⟩, ⟨3,11,false,(9657/31250)⟩, ⟨5,11,true,(513/4000)⟩, ⟨6,1,false,(349429/1000000)⟩, ⟨6,2,true,(320219/500000)⟩, ⟨7,12,true,(160991/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16019/125000),(505411/1000000)), ((132361/1000000),(349429/1000000)), ((320219/500000),(214209/250000)), ((29701/50000),(746617/1000000)), ((593693/1000000),(428753/500000)), ((593693/1000000),(826339/1000000)), ((31007/200000),(392549/1000000)), ((27273/125000),(535027/1000000)), ((61657/125000),(96617/125000)), ((343427/500000),(826339/1000000)), ((819281/1000000),1), ((513/4000),(9657/31250)), ((160991/500000),(31657/55000)), ((854709/1000000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(214209/250000)⟩, ⟨8,10,true,(819281/1000000)⟩, ⟨9,3,false,(746617/1000000)⟩, ⟨10,5,false,(826339/1000000)⟩, ⟨10,13,true,(854709/1000000)⟩, ⟨27,8,false,(96617/125000)⟩, ⟨11,9,false,(826339/1000000)⟩, ⟨12,9,true,(343427/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16019/125000),(505411/1000000)), ((132361/1000000),(349429/1000000)), ((320219/500000),(214209/250000)), ((29701/50000),(746617/1000000)), ((593693/1000000),(214209/250000)), ((29701/50000),(826339/1000000)), ((79603/500000),(382187/1000000)), ((221167/1000000),(504597/1000000)), ((135557/250000),(76439/100000)), ((343427/500000),(826339/1000000)), ((819281/1000000),1), ((513/4000),(9657/31250)), ((160991/500000),(31657/55000)), ((854709/1000000),1)]
def cutGroup6 : List Cut := [⟨13,7,true,(221167/1000000)⟩, ⟨14,6,true,(79603/500000)⟩, ⟨15,6,false,(382187/1000000)⟩, ⟨16,8,false,(76439/100000)⟩, ⟨17,7,false,(504597/1000000)⟩, ⟨18,8,true,(135557/250000)⟩, ⟨19,5,true,(29701/50000)⟩, ⟨20,4,false,(214209/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8023/62500),(504597/1000000)), ((133743/1000000),(349429/1000000)), ((320219/500000),(106197/125000)), ((29701/50000),(746617/1000000)), ((29701/50000),(106197/125000)), ((29701/50000),(823729/1000000)), ((79603/500000),(382187/1000000)), ((221167/1000000),(504597/1000000)), ((135557/250000),(76439/100000)), ((343427/500000),(826339/1000000)), ((819281/1000000),1), ((8023/62500),(9657/31250)), ((160991/500000),(31657/55000)), ((854709/1000000),1)]
def cutGroup7 : List Cut := [⟨21,0,true,(8023/62500)⟩, ⟨28,11,true,(8023/62500)⟩, ⟨22,2,false,(106197/125000)⟩, ⟨23,4,false,(106197/125000)⟩, ⟨24,5,false,(823729/1000000)⟩, ⟨25,1,true,(133743/1000000)⟩, ⟨29,0,false,(504597/1000000)⟩, ⟨26,4,true,(29701/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((64959/500000),(49533/100000)), ((67021/500000),(341499/1000000)), ((642119/1000000),(106197/125000)), ((119439/200000),(746617/1000000)), ((29701/50000),(106197/125000)), ((29701/50000),(823729/1000000)), ((79603/500000),(382187/1000000)), ((221167/1000000),(504597/1000000)), ((135557/250000),(76439/100000)), ((343427/500000),(826339/1000000)), ((819281/1000000),1), ((32493/250000),(27779/100000)), ((160991/500000),(31657/55000)), ((854709/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(64959/500000)⟩, ⟨1,1,true,(67021/500000)⟩, ⟨2,0,false,(49533/100000)⟩, ⟨3,3,true,(119439/200000)⟩, ⟨3,11,false,(27779/100000)⟩, ⟨5,11,true,(32493/250000)⟩, ⟨6,1,false,(341499/1000000)⟩, ⟨6,2,true,(642119/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64959/500000),(49533/100000)), ((67021/500000),(341499/1000000)), ((642119/1000000),(26537/31250)), ((119439/200000),(373017/500000)), ((29701/50000),(106197/125000)), ((29701/50000),(410947/500000)), ((79603/500000),(382187/1000000)), ((221167/1000000),(504597/1000000)), ((135557/250000),(735637/1000000)), ((343427/500000),(826339/1000000)), ((828981/1000000),1), ((32493/250000),(27779/100000)), ((40927/125000),(35661/62500)), ((429973/500000),1)]
def cutGroup9 : List Cut := [⟨7,12,true,(40927/125000)⟩, ⟨8,2,false,(26537/31250)⟩, ⟨8,10,true,(828981/1000000)⟩, ⟨9,3,false,(373017/500000)⟩, ⟨30,12,false,(35661/62500)⟩, ⟨10,5,false,(410947/500000)⟩, ⟨10,13,true,(429973/500000)⟩, ⟨27,8,false,(735637/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64959/500000),(49533/100000)), ((67021/500000),(341499/1000000)), ((642119/1000000),(26537/31250)), ((119439/200000),(373017/500000)), ((29701/50000),(106197/125000)), ((29701/50000),(410947/500000)), ((1649/10000),(357217/1000000)), ((111463/500000),(245943/500000)), ((543847/1000000),(735637/1000000)), ((688741/1000000),(410947/500000)), ((828981/1000000),1), ((32493/250000),(27779/100000)), ((40927/125000),(55259/100000)), ((429973/500000),1)]
def cutGroup10 : List Cut := [⟨11,9,false,(410947/500000)⟩, ⟨11,12,false,(55259/100000)⟩, ⟨12,9,true,(688741/1000000)⟩, ⟨13,7,true,(111463/500000)⟩, ⟨14,6,true,(1649/10000)⟩, ⟨15,6,false,(357217/1000000)⟩, ⟨17,7,false,(245943/500000)⟩, ⟨18,8,true,(543847/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((32511/250000),(49533/100000)), ((67229/500000),(341499/1000000)), ((642119/1000000),(13266/15625)), ((119439/200000),(373017/500000)), ((29701/50000),(13266/15625)), ((119439/200000),(410853/500000)), ((1649/10000),(357217/1000000)), ((111463/500000),(245943/500000)), ((543847/1000000),(735637/1000000)), ((688741/1000000),(410947/500000)), ((828981/1000000),1), ((32511/250000),(27779/100000)), ((40927/125000),(55259/100000)), ((429973/500000),1)]
def cutGroup11 : List Cut := [⟨19,5,true,(119439/200000)⟩, ⟨20,4,false,(26537/31250)⟩, ⟨21,0,true,(32511/250000)⟩, ⟨28,11,true,(32511/250000)⟩, ⟨22,2,false,(13266/15625)⟩, ⟨23,4,false,(13266/15625)⟩, ⟨24,5,false,(410853/500000)⟩, ⟨25,1,true,(67229/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨29,0,false,(245943/500000)⟩, ⟨26,4,true,(119439/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-393915061187/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-2473581931/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((3979471549/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-279624522067/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-7322810747/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-337091801233/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-11618376461/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-113130622571/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-256963427/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-32850564167/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-45101167717/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-105309/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11683065861/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((81667309603/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-36386027873/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((19788992809/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((39787559319/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-40710521213/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-81427102199/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
  exact ht21

def seeds : List Endpoint := [⟨149, false, (80561/200000)⟩, ⟨145, false, (80561/200000)⟩, ⟨139, false, (67199509737/100000000000)⟩, ⟨135, false, (13266/15625)⟩, ⟨349, false, (296330068951/500000000000)⟩, ⟨134, false, (96639446379/125000000000)⟩, ⟨129, false, (257476870623/500000000000)⟩, ⟨127, false, (302270769267/500000000000)⟩, ⟨249, false, (75030844719/100000000000)⟩, ⟨124, false, (50720705889/62500000000)⟩, ⟨245, false, (117839555457/200000000000)⟩, ⟨123, false, (146790792399/250000000000)⟩, ⟨235, false, (357283/500000)⟩, ⟨234, false, (133272632811/250000000000)⟩, ⟨58, false, (217489/250000)⟩, ⟨48, false, (61599/100000)⟩, ⟨35, false, (13266/15625)⟩, ⟨34, false, (5528623059/7812500000)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨24, false, (144669321963/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (35325248501/250000000000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (14788506739/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (75650584957/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (171697510681/1000000000000)⟩, ⟨346, true, (3905047339/15625000000)⟩, ⟨134, true, (119439/200000)⟩, ⟨345, true, (2359/15625)⟩, ⟨289, true, (180284613541/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (82160444543/200000000000)⟩, ⟨249, true, (102198559463/250000000000)⟩, ⟨124, true, (119439/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2283876941/7812500000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (80561/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((80561/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (80561/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((80561/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (67199509737/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((67199509737/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (13266/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((13266/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (296330068951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((296330068951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (96639446379/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((96639446379/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (257476870623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((257476870623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (302270769267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((302270769267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (75030844719/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((75030844719/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (50720705889/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((50720705889/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (117839555457/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((117839555457/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (146790792399/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((146790792399/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (357283/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((357283/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (133272632811/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((133272632811/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (217489/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((217489/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (61599/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((61599/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13266/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13266/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5528623059/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5528623059/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (222665853813/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((222665853813/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (144669321963/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((144669321963/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,8) true (35325248501/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 8 false
              [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10])] ((-35325248501/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,7) false (14788506739/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 7 true
              [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7])] ((-14788506739/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (75650584957/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-75650584957/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (171697510681/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-171697510681/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (3905047339/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-3905047339/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (119439/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-119439/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (2359/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-2359/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (180284613541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-180284613541/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (82160444543/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-82160444543/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (102198559463/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-102198559463/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (119439/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-119439/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (2283876941/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2283876941/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(1,[457, 179]), (-1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [[(-1,[157, 269]), (1,[179, 256]), (-1,[579, 126]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,0,6,7,9⟩
def clause : Clause := [[(-1,[26, 279]), (-1,[27, 269]), (1,[29, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,3,1,7,9⟩
def clause : Clause := [[(-1,[123, 279]), (-1,[237, 129]), (1,[239, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,1,7,9⟩
def clause : Clause := [[(-1,[15, 579]), (-1,[57, 159]), (1,[59, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,1,6,7,9⟩
def clause : Clause := [[(-1,[156, 579]), (1,[157, 569]), (-1,[159, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(1,[36, 468]), (-1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (-1,[257, 479]), (1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 5 2 3 8 9
def clause : Clause := [[(-1,[238, 59]), (-1,[389, 25]), (1,[289, 35]), (-1,[239, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (1,[146, 29]), (-1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(-1,[567, 149]), (1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (-1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(1,[236]), (-1,[267]), (-1,[237]), (1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(1,[127]), (-1,[279]), (-1,[129]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,1,6,7,9⟩
def clause : Clause := [[(-1,[146, 479]), (-1,[147, 469]), (1,[149, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(-1,[347, 567]), (-1,[357, 467]), (1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 4 5 1 7
def clause : Clause := [[(1,[145, 67]), (-1,[157, 46]), (-1,[147, 56]), (-1,[457, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 59, 39], ⟨34, true, (435923/1000000)⟩⟩, ⟨.polynomial 1, [60, 54, 25], ⟨48, true, (3273/10000)⟩⟩, ⟨.polynomial 1, [17, 61, 55], ⟨468, false, (42999/100000)⟩⟩, ⟨.polynomial 2, [41, 33, 26], ⟨349, true, (357697/1000000)⟩⟩, ⟨.polynomial 3, [39, 36, 25], ⟨356, true, (66777/200000)⟩⟩, ⟨.polynomial 4, [6, 34, 31], ⟨157, false, (43361/200000)⟩⟩, ⟨.polynomial 5, [6, 32, 29], ⟨179, false, (43361/200000)⟩⟩, ⟨.polynomial 6, [67, 60, 66, 64, 22], ⟨56, true, (148913/1000000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (148913/1000000)⟩, ⟨179, false, (43361/200000)⟩, ⟨157, false, (43361/200000)⟩, ⟨356, true, (66777/200000)⟩, ⟨349, true, (357697/1000000)⟩, ⟨468, false, (42999/100000)⟩, ⟨48, true, (3273/10000)⟩, ⟨34, true, (435923/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [58, 51, 57, 54, 14], ⟨246, true, (2271/12500)⟩⟩, ⟨.polynomial 8, [75, 43, 72, 60, 21], ⟨38, true, (102427/1000000)⟩⟩, ⟨.polynomial 9, [62, 47, 61, 50, 23], ⟨138, true, (19107/125000)⟩⟩, ⟨.polynomial 10, [61, 34, 60, 37, 11], ⟨247, true, (232263/1000000)⟩⟩, ⟨.polynomial 11, [52, 35, 8, 38, 12], ⟨347, true, (110233/500000)⟩⟩, ⟨.polynomial 12, [78, 48, 76, 60, 25], ⟨57, true, (63317/500000)⟩⟩, ⟨.polynomial 13, [62, 49, 61, 50, 8], ⟨235, true, (435823/1000000)⟩⟩, ⟨.polynomial 13, [63, 50, 62, 51, 27], ⟨157, true, (16529/125000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (16529/125000)⟩, ⟨235, true, (435823/1000000)⟩, ⟨57, true, (63317/500000)⟩, ⟨347, true, (110233/500000)⟩, ⟨247, true, (232263/1000000)⟩, ⟨138, true, (19107/125000)⟩, ⟨38, true, (102427/1000000)⟩, ⟨246, true, (2271/12500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [64, 36, 63, 38, 10], ⟨259, true, (216109/1000000)⟩⟩, ⟨.polynomial 15, [79, 42, 72, 57, 19], ⟨14, true, (198483/1000000)⟩⟩, ⟨.polynomial 16, [80, 40, 73, 54, 20], ⟨15, true, (1912/15625)⟩⟩, ⟨.polynomial 17, [69, 52, 65, 59, 30], ⟨146, true, (189177/1000000)⟩⟩, ⟨.polynomial 18, [72, 45, 65, 60, 29], ⟨139, true, (301231/1000000)⟩⟩, ⟨.polynomial 19, [47, 41, 44, 5, 14], ⟨457, true, (48307/500000)⟩⟩, ⟨.polynomial 20, [12, 50, 79, 59, 37], ⟨358, true, (120241/1000000)⟩⟩, ⟨.polynomial 21, [69, 81, 66, 5, 68, 82, 42], ⟨169, true, (4863/40000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (4863/40000)⟩, ⟨358, true, (120241/1000000)⟩, ⟨457, true, (48307/500000)⟩, ⟨139, true, (301231/1000000)⟩, ⟨146, true, (189177/1000000)⟩, ⟨15, true, (1912/15625)⟩, ⟨14, true, (198483/1000000)⟩, ⟨259, true, (216109/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [57, 81, 55, 5, 13, 16, 40], ⟨168, true, (14529/125000)⟩⟩, ⟨.polynomial 23, [50, 86, 4, 84, 21, 81, 30], ⟨69, true, (4513/40000)⟩⟩, ⟨.polynomial 24, [52, 9, 49, 74, 51, 73, 36], ⟨179, true, (14299/100000)⟩⟩, ⟨.polynomial 25, [11, 70, 47, 73, 49, 71, 20], ⟨256, true, (136507/1000000)⟩⟩, ⟨.polynomial 26, [87, 70, 81, 77, 26, 71, 46], ⟨468, true, (229019/1000000)⟩⟩, ⟨.polynomial 27, [14, 55, 64, 79, 76, 69, 30], ⟨237, true, (75277/200000)⟩⟩, ⟨.polynomial 28, [77, 55, 50, 80, 13, 56, 31], ⟨279, true, (7881/31250)⟩⟩, ⟨.polynomial 29, [26, 57, 52, 71, 66, 11, 32], ⟨367, true, (51729/200000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (51729/200000)⟩, ⟨279, true, (7881/31250)⟩, ⟨237, true, (75277/200000)⟩, ⟨468, true, (229019/1000000)⟩, ⟨256, true, (136507/1000000)⟩, ⟨179, true, (14299/100000)⟩, ⟨69, true, (4513/40000)⟩, ⟨168, true, (14529/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [95, 58, 13, 19, 94, 10, 35], ⟨47, true, (69771/500000)⟩⟩, ⟨.polynomial 31, [83, 53, 58, 80, 78, 11, 41], ⟨157, true, (144529/1000000)⟩⟩, ⟨.polynomial 32, [95, 88, 2], ⟨37, true, (88929/200000)⟩⟩, ⟨.polynomial 33, [2, 21, 13], ⟨45, true, (36279/100000)⟩⟩, ⟨.polynomial 34, [95, 89, 7], ⟨48, true, (415019/1000000)⟩⟩, ⟨.polynomial 35, [7, 84, 72], ⟨235, true, (112477/200000)⟩⟩, ⟨.polynomial 36, [26, 7, 61], ⟨249, true, (115491/200000)⟩⟩, ⟨.polynomial 37, [86, 46, 33], ⟨125, false, (728347/1000000)⟩⟩]
def state4 : List Endpoint := [⟨125, false, (728347/1000000)⟩, ⟨249, true, (115491/200000)⟩, ⟨235, true, (112477/200000)⟩, ⟨48, true, (415019/1000000)⟩, ⟨45, true, (36279/100000)⟩, ⟨37, true, (88929/200000)⟩, ⟨157, true, (144529/1000000)⟩, ⟨47, true, (69771/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨125, false, (728347/1000000)⟩, ⟨249, true, (115491/200000)⟩, ⟨235, true, (112477/200000)⟩, ⟨48, true, (415019/1000000)⟩, ⟨45, true, (36279/100000)⟩, ⟨37, true, (88929/200000)⟩, ⟨157, true, (144529/1000000)⟩, ⟨47, true, (69771/500000)⟩, ⟨367, true, (51729/200000)⟩, ⟨279, true, (7881/31250)⟩, ⟨237, true, (75277/200000)⟩, ⟨256, true, (136507/1000000)⟩, ⟨179, true, (14299/100000)⟩, ⟨69, true, (4513/40000)⟩, ⟨168, true, (14529/125000)⟩, ⟨169, true, (4863/40000)⟩, ⟨358, true, (120241/1000000)⟩, ⟨457, true, (48307/500000)⟩, ⟨139, true, (301231/1000000)⟩, ⟨15, true, (1912/15625)⟩, ⟨57, true, (63317/500000)⟩, ⟨347, true, (110233/500000)⟩, ⟨247, true, (232263/1000000)⟩, ⟨138, true, (19107/125000)⟩, ⟨38, true, (102427/1000000)⟩, ⟨246, true, (2271/12500)⟩, ⟨56, true, (148913/1000000)⟩, ⟨179, false, (43361/200000)⟩, ⟨468, false, (42999/100000)⟩, ⟨34, true, (435923/1000000)⟩, ⟨149, false, (80561/200000)⟩, ⟨145, false, (80561/200000)⟩, ⟨139, false, (67199509737/100000000000)⟩, ⟨349, false, (296330068951/500000000000)⟩, ⟨129, false, (257476870623/500000000000)⟩, ⟨249, false, (75030844719/100000000000)⟩, ⟨124, false, (50720705889/62500000000)⟩, ⟨245, false, (117839555457/200000000000)⟩, ⟨123, false, (146790792399/250000000000)⟩, ⟨234, false, (133272632811/250000000000)⟩, ⟨58, false, (217489/250000)⟩, ⟨48, false, (61599/100000)⟩, ⟨35, false, (13266/15625)⟩, ⟨34, false, (5528623059/7812500000)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨24, false, (144669321963/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (75650584957/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119439/200000)⟩, ⟨345, true, (2359/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (119439/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 37, 39, 40, 41, 42, 44, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 70, 73, 75, 76, 77, 80, 81, 83, 86, 87, 90, 91, 93, 95, 96, 97, 99, 101, 102, 103, 104, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [61, 60, 15], ⟨129, true, (12303/40000)⟩⟩, ⟨.polynomial 39, [22, 54, 50], ⟨349, true, (203233/500000)⟩⟩, ⟨.polynomial 40, [57, 10, 49], ⟨356, true, (88929/200000)⟩⟩, ⟨.polynomial 41, [20, 53, 9], ⟨145, true, (334143/1000000)⟩⟩, ⟨.polynomial 42, [54, 53, 16], ⟨149, true, (32899/100000)⟩⟩, ⟨.polynomial 43, [7, 42], ⟨234, true, (119239/500000)⟩⟩, ⟨.polynomial 44, [2], ⟨134, false, (665857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [52, 32, 76, 80, 73, 6, 2], ⟨169, true, (16541/100000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (16541/100000)⟩, ⟨134, false, (665857/1000000)⟩, ⟨234, true, (119239/500000)⟩, ⟨149, true, (32899/100000)⟩, ⟨145, true, (334143/1000000)⟩, ⟨356, true, (88929/200000)⟩, ⟨349, true, (203233/500000)⟩, ⟨129, true, (12303/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [52, 68, 21, 81, 37, 2, 6], ⟨346, true, (39349/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 0, 78, 79, 28, 65, 5], ⟨156, true, (53413/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [52, 7, 36, 80, 52], ⟨36, false, (127733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [53, 8, 37, 81, 35, 51], ⟨68, false, (1219/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 9, 38, 82, 15, 69, 64], ⟨468, true, (52329/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [55, 10, 39, 83, 81, 29], ⟨568, true, (192273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [56, 69, 34, 19, 82, 30], ⟨578, true, (93953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [56, 2, 80, 84, 19, 83], ⟨56, true, (3191/20000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (3191/20000)⟩, ⟨578, true, (93953/1000000)⟩, ⟨568, true, (192273/500000)⟩, ⟨468, true, (52329/200000)⟩, ⟨68, false, (1219/5000)⟩, ⟨36, false, (127733/500000)⟩, ⟨156, true, (53413/250000)⟩, ⟨346, true, (39349/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 3, 81, 85, 58, 75, 32], ⟨356, false, (17241/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [58, 4, 82, 86, 57, 69], ⟨568, false, (59323/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 4, 83, 2, 92, 20, 82], ⟨236, true, (71589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 36, 81, 41, 18, 14, 67], ⟨179, true, (82717/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [20, 10, 81, 31, 84, 36, 43], ⟨368, true, (6731/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [55, 13, 81, 82, 84, 22], ⟨246, true, (10607/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 14, 82, 83, 16, 80, 20], ⟨346, true, (417/1250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [57, 15, 83, 84, 85, 29, 69], ⟨567, true, (51153/500000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (51153/500000)⟩, ⟨346, true, (417/1250)⟩, ⟨246, true, (10607/50000)⟩, ⟨368, true, (6731/62500)⟩, ⟨179, true, (82717/500000)⟩, ⟨236, true, (71589/500000)⟩, ⟨568, false, (59323/100000)⟩, ⟨356, false, (17241/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [57, 73, 77, 45, 5, 2, 84], ⟨267, true, (119569/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [8, 1, 33, 80, 67, 14], ⟨37, false, (591533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 2, 34, 81, 98, 10], ⟨57, true, (31117/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 3, 35, 82, 51, 67, 15], ⟨78, false, (116819/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [11, 4, 36, 83, 11], ⟨367, false, (178203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 5, 37, 84, 85, 19], ⟨157, true, (148239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 0, 80, 47, 99, 14, 97], ⟨67, true, (21673/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 1, 81, 48, 8, 28, 85], ⟨367, true, (65683/250000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (65683/250000)⟩, ⟨67, true, (21673/200000)⟩, ⟨157, true, (148239/1000000)⟩, ⟨367, false, (178203/500000)⟩, ⟨78, false, (116819/200000)⟩, ⟨57, true, (31117/200000)⟩, ⟨37, false, (591533/1000000)⟩, ⟨267, true, (119569/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [63, 2, 82, 49, 89, 48, 55], ⟨378, true, (56823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [64, 3, 83, 50, 20, 19, 47], ⟨678, true, (46339/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [64, 14, 83, 84, 97, 35], ⟨247, true, (67801/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [65, 15, 84, 85, 71, 69], ⟨127, false, (555691/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [66, 16, 85, 86, 71, 35], ⟨279, false, (10401/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [67, 17, 86, 87, 95, 35], ⟨347, true, (115863/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [68, 18, 87, 88, 31, 70], ⟨137, false, (128581/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,5, false⟩, [69, 19, 88, 89, 35, 90], ⟨457, true, (98619/1000000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (98619/1000000)⟩, ⟨137, false, (128581/250000)⟩, ⟨347, true, (115863/500000)⟩, ⟨279, false, (10401/31250)⟩, ⟨127, false, (555691/1000000)⟩, ⟨247, true, (67801/250000)⟩, ⟨678, true, (46339/200000)⟩, ⟨378, true, (56823/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨457, true, (98619/1000000)⟩, ⟨137, false, (128581/250000)⟩, ⟨347, true, (115863/500000)⟩, ⟨279, false, (10401/31250)⟩, ⟨127, false, (555691/1000000)⟩, ⟨247, true, (67801/250000)⟩, ⟨678, true, (46339/200000)⟩, ⟨378, true, (56823/500000)⟩, ⟨367, true, (65683/250000)⟩, ⟨67, true, (21673/200000)⟩, ⟨157, true, (148239/1000000)⟩, ⟨367, false, (178203/500000)⟩, ⟨78, false, (116819/200000)⟩, ⟨57, true, (31117/200000)⟩, ⟨37, false, (591533/1000000)⟩, ⟨267, true, (119569/1000000)⟩, ⟨567, true, (51153/500000)⟩, ⟨346, true, (417/1250)⟩, ⟨368, true, (6731/62500)⟩, ⟨179, true, (82717/500000)⟩, ⟨236, true, (71589/500000)⟩, ⟨568, false, (59323/100000)⟩, ⟨356, false, (17241/31250)⟩, ⟨56, true, (3191/20000)⟩, ⟨578, true, (93953/1000000)⟩, ⟨468, true, (52329/200000)⟩, ⟨156, true, (53413/250000)⟩, ⟨169, true, (16541/100000)⟩, ⟨134, false, (665857/1000000)⟩, ⟨356, true, (88929/200000)⟩, ⟨235, true, (112477/200000)⟩, ⟨47, true, (69771/500000)⟩, ⟨279, true, (7881/31250)⟩, ⟨237, true, (75277/200000)⟩, ⟨256, true, (136507/1000000)⟩, ⟨139, true, (301231/1000000)⟩, ⟨15, true, (1912/15625)⟩, ⟨179, false, (43361/200000)⟩, ⟨468, false, (42999/100000)⟩, ⟨149, false, (80561/200000)⟩, ⟨145, false, (80561/200000)⟩, ⟨139, false, (67199509737/100000000000)⟩, ⟨129, false, (257476870623/500000000000)⟩, ⟨249, false, (75030844719/100000000000)⟩, ⟨124, false, (50720705889/62500000000)⟩, ⟨245, false, (117839555457/200000000000)⟩, ⟨123, false, (146790792399/250000000000)⟩, ⟨234, false, (133272632811/250000000000)⟩, ⟨58, false, (217489/250000)⟩, ⟨48, false, (61599/100000)⟩, ⟨35, false, (13266/15625)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨24, false, (144669321963/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119439/200000)⟩, ⟨345, true, (2359/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (119439/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 30, 32, 33, 37, 42, 47, 49, 50, 51, 58, 59, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [39, 19, 55, 56, 40, 54], ⟨157, false, (97667/500000)⟩⟩, ⟨.polynomial 45, [77, 24, 35], ⟨25, true, (389057/1000000)⟩⟩, ⟨.polynomial 46, [78, 11, 17], ⟨27, true, (160467/500000)⟩⟩, ⟨.polynomial 0, [77, 76, 20], ⟨34, true, (1299/2500)⟩⟩, ⟨.polynomial 47, [78, 27, 33], ⟨35, true, (139439/200000)⟩⟩, ⟨.polynomial 48, [36, 18, 5], ⟨45, true, (196873/500000)⟩⟩, ⟨.polynomial 1, [79, 75, 31], ⟨48, true, (89529/200000)⟩⟩, ⟨.polynomial 49, [27, 72, 66], ⟨123, true, (164589/500000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (164589/500000)⟩, ⟨48, true, (89529/200000)⟩, ⟨45, true, (196873/500000)⟩, ⟨35, true, (139439/200000)⟩, ⟨34, true, (1299/2500)⟩, ⟨27, true, (160467/500000)⟩, ⟨25, true, (389057/1000000)⟩, ⟨157, false, (97667/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [13, 40, 63], ⟨249, true, (154099/250000)⟩⟩, ⟨.polynomial 51, [43, 74, 35], ⟨125, true, (443159/1000000)⟩⟩, ⟨.polynomial 52, [75, 74, 37], ⟨129, true, (35141/100000)⟩⟩, ⟨.polynomial 2, [13, 69, 66], ⟨349, true, (208863/500000)⟩⟩, ⟨.polynomial 3, [72, 20, 28], ⟨356, true, (229019/500000)⟩⟩, ⟨.polynomial 4, [13, 69, 23], ⟨145, true, (169929/500000)⟩⟩, ⟨.polynomial 5, [70, 69, 33], ⟨149, true, (175717/500000)⟩⟩, ⟨.polynomial 53, [31, 39, 21], ⟨568, true, (213977/500000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (213977/500000)⟩, ⟨149, true, (175717/500000)⟩, ⟨145, true, (169929/500000)⟩, ⟨356, true, (229019/500000)⟩, ⟨349, true, (208863/500000)⟩, ⟨129, true, (35141/100000)⟩, ⟨125, true, (443159/1000000)⟩, ⟨249, true, (154099/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [10, 85, 89, 88, 65], ⟨56, true, (2566/15625)⟩⟩, ⟨.polynomial 54, [93, 49, 14, 81, 68], ⟨267, true, (119687/1000000)⟩⟩, ⟨.polynomial 55, [10, 50, 51, 7, 22], ⟨239, true, (96853/250000)⟩⟩, ⟨.polynomial 7, [86, 83, 10, 84, 61], ⟨246, true, (219173/1000000)⟩⟩, ⟨.polynomial 56, [97, 81, 16, 88, 67], ⟨38, true, (10687/100000)⟩⟩, ⟨.polynomial 57, [51, 82, 89, 84, 68], ⟨358, true, (3889/31250)⟩⟩, ⟨.polynomial 9, [14, 83, 90, 84, 69], ⟨138, true, (161609/1000000)⟩⟩, ⟨.polynomial 58, [84, 58, 11, 0, 51], ⟨389, true, (71729/500000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (71729/500000)⟩, ⟨138, true, (161609/1000000)⟩, ⟨358, true, (3889/31250)⟩, ⟨38, true, (10687/100000)⟩, ⟨246, true, (219173/1000000)⟩, ⟨239, true, (96853/250000)⟩, ⟨267, true, (119687/1000000)⟩, ⟨56, true, (2566/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [91, 79, 15, 80, 63], ⟨247, true, (56039/200000)⟩⟩, ⟨.polynomial 11, [87, 80, 13, 81, 64], ⟨347, true, (9373/40000)⟩⟩, ⟨.polynomial 59, [21, 42, 9, 86, 48], ⟨57, true, (78483/500000)⟩⟩, ⟨.polynomial 60, [63, 80, 0, 81, 26], ⟨59, true, (132993/1000000)⟩⟩, ⟨.polynomial 61, [54, 81, 82, 44, 27], ⟨569, true, (15043/100000)⟩⟩, ⟨.polynomial 15, [104, 14, 99, 91, 70], ⟨14, true, (228557/1000000)⟩⟩, ⟨.polynomial 62, [0, 84, 100, 16, 69], ⟨15, true, (32809/250000)⟩⟩, ⟨.polynomial 18, [23, 16, 20, 93, 75], ⟨139, true, (100287/250000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (100287/250000)⟩, ⟨15, true, (32809/250000)⟩, ⟨14, true, (228557/1000000)⟩, ⟨569, true, (15043/100000)⟩, ⟨59, true, (132993/1000000)⟩, ⟨57, true, (78483/500000)⟩, ⟨347, true, (9373/40000)⟩, ⟨247, true, (56039/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨139, true, (100287/250000)⟩, ⟨15, true, (32809/250000)⟩, ⟨14, true, (228557/1000000)⟩, ⟨569, true, (15043/100000)⟩, ⟨59, true, (132993/1000000)⟩, ⟨347, true, (9373/40000)⟩, ⟨247, true, (56039/200000)⟩, ⟨389, true, (71729/500000)⟩, ⟨138, true, (161609/1000000)⟩, ⟨358, true, (3889/31250)⟩, ⟨38, true, (10687/100000)⟩, ⟨246, true, (219173/1000000)⟩, ⟨239, true, (96853/250000)⟩, ⟨267, true, (119687/1000000)⟩, ⟨568, true, (213977/500000)⟩, ⟨149, true, (175717/500000)⟩, ⟨356, true, (229019/500000)⟩, ⟨349, true, (208863/500000)⟩, ⟨129, true, (35141/100000)⟩, ⟨125, true, (443159/1000000)⟩, ⟨249, true, (154099/250000)⟩, ⟨48, true, (89529/200000)⟩, ⟨25, true, (389057/1000000)⟩, ⟨157, false, (97667/500000)⟩, ⟨137, false, (128581/250000)⟩, ⟨279, false, (10401/31250)⟩, ⟨378, true, (56823/500000)⟩, ⟨67, true, (21673/200000)⟩, ⟨367, false, (178203/500000)⟩, ⟨78, false, (116819/200000)⟩, ⟨37, false, (591533/1000000)⟩, ⟨567, true, (51153/500000)⟩, ⟨346, true, (417/1250)⟩, ⟨368, true, (6731/62500)⟩, ⟨179, true, (82717/500000)⟩, ⟨568, false, (59323/100000)⟩, ⟨134, false, (665857/1000000)⟩, ⟨235, true, (112477/200000)⟩, ⟨279, true, (7881/31250)⟩, ⟨179, false, (43361/200000)⟩, ⟨468, false, (42999/100000)⟩, ⟨149, false, (80561/200000)⟩, ⟨145, false, (80561/200000)⟩, ⟨249, false, (75030844719/100000000000)⟩, ⟨245, false, (117839555457/200000000000)⟩, ⟨123, false, (146790792399/250000000000)⟩, ⟨58, false, (217489/250000)⟩, ⟨48, false, (61599/100000)⟩, ⟨35, false, (13266/15625)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨24, false, (144669321963/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119439/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (119439/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 25, 30, 31, 33, 35, 39, 41, 43, 44, 46, 48, 49, 50, 51, 53, 60, 62, 64, 69, 70, 71, 72, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 63, [70, 33, 66, 32, 40], ⟨36, true, (19089/200000)⟩⟩, ⟨.polynomial 64, [0, 32, 28, 17, 29], ⟨56, true, (166663/1000000)⟩⟩, ⟨.polynomial 65, [0, 35, 68, 18, 37], ⟨36, true, (51031/500000)⟩⟩, ⟨.polynomial 66, [9, 54, 66, 56, 28], ⟨457, true, (52139/500000)⟩⟩, ⟨.polynomial 67, [29, 27, 67, 38, 55], ⟨127, false, (106727/200000)⟩⟩, ⟨.polynomial 68, [23, 56, 43, 57, 44], ⟨259, true, (258919/1000000)⟩⟩, ⟨.polynomial 69, [71, 10, 13, 28, 18, 75, 54], ⟨289, true, (19849/50000)⟩⟩, ⟨.polynomial 22, [64, 76, 40, 8, 15, 5, 55], ⟨168, true, (124389/1000000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (124389/1000000)⟩, ⟨289, true, (19849/50000)⟩, ⟨259, true, (258919/1000000)⟩, ⟨127, false, (106727/200000)⟩, ⟨457, true, (52139/500000)⟩, ⟨36, true, (51031/500000)⟩, ⟨56, true, (166663/1000000)⟩, ⟨36, true, (19089/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [23, 5, 8, 78, 25, 76, 44], ⟨69, true, (168239/1000000)⟩⟩, ⟨.polynomial 24, [63, 3, 62, 28, 24, 72, 53], ⟨179, true, (10393/62500)⟩⟩, ⟨.polynomial 70, [12, 71, 78, 30, 80, 28, 59], ⟨146, true, (3123/12500)⟩⟩, ⟨.polynomial 26, [81, 4, 77, 31, 32, 72, 60], ⟨468, true, (305109/1000000)⟩⟩, ⟨.polynomial 27, [49, 66, 70, 76, 75, 72, 54], ⟨237, true, (81121/200000)⟩⟩, ⟨.polynomial 28, [76, 28, 64, 77, 7, 67, 55], ⟨279, true, (278799/1000000)⟩⟩, ⟨.polynomial 29, [30, 68, 45, 74, 72, 3, 56], ⟨367, true, (315113/1000000)⟩⟩, ⟨.polynomial 29, [43, 57, 31, 69, 46, 75, 4], ⟨357, false, (79787/500000)⟩⟩]
def state15 : List Endpoint := [⟨357, false, (79787/500000)⟩, ⟨367, true, (315113/1000000)⟩, ⟨279, true, (278799/1000000)⟩, ⟨237, true, (81121/200000)⟩, ⟨468, true, (305109/1000000)⟩, ⟨146, true, (3123/12500)⟩, ⟨179, true, (10393/62500)⟩, ⟨69, true, (168239/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 71, [47, 31, 67, 5, 19, 70, 58], ⟨679, true, (181673/1000000)⟩⟩, ⟨.polynomial 31, [81, 68, 32, 80, 35, 13, 60], ⟨157, true, (8321/50000)⟩⟩, ⟨.polynomial 72, [0, 6, 72, 32, 14, 10, 60], ⟨678, true, (32133/125000)⟩⟩, ⟨.polynomial 32, [16, 46, 4], ⟨37, true, (26277/50000)⟩⟩, ⟨.polynomial 34, [90, 86, 8], ⟨48, true, (491109/1000000)⟩⟩, ⟨.polynomial 73, [48, 87, 2], ⟨78, true, (458429/1000000)⟩⟩, ⟨.polynomial 74, [9, 35, 50], ⟨236, true, (84443/500000)⟩⟩, ⟨.polynomial 36, [29, 9, 76], ⟨249, true, (325997/500000)⟩⟩]
def state16 : List Endpoint := [⟨249, true, (325997/500000)⟩, ⟨236, true, (84443/500000)⟩, ⟨78, true, (458429/1000000)⟩, ⟨48, true, (491109/1000000)⟩, ⟨37, true, (26277/50000)⟩, ⟨678, true, (32133/125000)⟩, ⟨157, true, (8321/50000)⟩, ⟨679, true, (181673/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨249, true, (325997/500000)⟩, ⟨236, true, (84443/500000)⟩, ⟨78, true, (458429/1000000)⟩, ⟨48, true, (491109/1000000)⟩, ⟨37, true, (26277/50000)⟩, ⟨157, true, (8321/50000)⟩, ⟨679, true, (181673/1000000)⟩, ⟨357, false, (79787/500000)⟩, ⟨367, true, (315113/1000000)⟩, ⟨279, true, (278799/1000000)⟩, ⟨146, true, (3123/12500)⟩, ⟨179, true, (10393/62500)⟩, ⟨69, true, (168239/1000000)⟩, ⟨127, false, (106727/200000)⟩, ⟨457, true, (52139/500000)⟩, ⟨36, true, (51031/500000)⟩, ⟨56, true, (166663/1000000)⟩, ⟨347, true, (9373/40000)⟩, ⟨247, true, (56039/200000)⟩, ⟨389, true, (71729/500000)⟩, ⟨138, true, (161609/1000000)⟩, ⟨358, true, (3889/31250)⟩, ⟨38, true, (10687/100000)⟩, ⟨246, true, (219173/1000000)⟩, ⟨129, true, (35141/100000)⟩, ⟨137, false, (128581/250000)⟩, ⟨378, true, (56823/500000)⟩, ⟨67, true, (21673/200000)⟩, ⟨78, false, (116819/200000)⟩, ⟨37, false, (591533/1000000)⟩, ⟨567, true, (51153/500000)⟩, ⟨179, false, (43361/200000)⟩, ⟨149, false, (80561/200000)⟩, ⟨145, false, (80561/200000)⟩, ⟨249, false, (75030844719/100000000000)⟩, ⟨245, false, (117839555457/200000000000)⟩, ⟨123, false, (146790792399/250000000000)⟩, ⟨58, false, (217489/250000)⟩, ⟨48, false, (61599/100000)⟩, ⟨35, false, (13266/15625)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨24, false, (144669321963/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119439/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (119439/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15, 19, 20, 21, 22, 29, 30, 31, 32, 33, 34, 35, 42, 48, 50, 51, 53, 54, 55, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 75, [24, 9, 31], ⟨127, true, (103351/250000)⟩⟩, ⟨.polynomial 76, [18, 8, 15], ⟨345, true, (179029/1000000)⟩⟩, ⟨.polynomial 39, [19, 49, 46], ⟨349, true, (16813/40000)⟩⟩, ⟨.polynomial 40, [52, 11, 33], ⟨356, true, (510419/1000000)⟩⟩, ⟨.polynomial 77, [29, 51, 35], ⟨139, false, (638129/1000000)⟩⟩, ⟨.polynomial 42, [50, 49, 16], ⟨149, true, (11009/31250)⟩⟩, ⟨.polynomial 78, [37, 19], ⟨129, false, (56653/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [48, 30, 67, 68, 65, 31, 1], ⟨169, true, (176199/1000000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (176199/1000000)⟩, ⟨129, false, (56653/125000)⟩, ⟨149, true, (11009/31250)⟩, ⟨139, false, (638129/1000000)⟩, ⟨356, true, (510419/1000000)⟩, ⟨349, true, (16813/40000)⟩, ⟨345, true, (179029/1000000)⟩, ⟨127, true, (103351/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 4, 24, 23, 11, 58, 54], ⟨468, true, (20771/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [38, 17, 36, 24, 31, 37], ⟨68, false, (36591/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 7,8, true⟩, [39, 18, 37, 25, 12, 36], ⟨678, true, (132513/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [49, 2, 68, 71, 50, 9, 32], ⟨356, false, (546841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [40, 1, 69, 39, 16, 34], ⟨36, true, (6469/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 61, 66, 14, 13, 10, 7], ⟨469, true, (205267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [49, 28, 68, 32, 38, 8, 57], ⟨179, true, (8983/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [8, 7, 67, 68, 71, 35, 34], ⟨368, true, (14679/125000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (14679/125000)⟩, ⟨179, true, (8983/50000)⟩, ⟨469, true, (205267/500000)⟩, ⟨36, true, (6469/62500)⟩, ⟨356, false, (546841/1000000)⟩, ⟨678, true, (132513/500000)⟩, ⟨68, false, (36591/250000)⟩, ⟨468, true, (20771/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨368, true, (14679/125000)⟩, ⟨179, true, (8983/50000)⟩, ⟨469, true, (205267/500000)⟩, ⟨36, true, (6469/62500)⟩, ⟨356, false, (546841/1000000)⟩, ⟨68, false, (36591/250000)⟩, ⟨169, true, (176199/1000000)⟩, ⟨129, false, (56653/125000)⟩, ⟨139, false, (638129/1000000)⟩, ⟨349, true, (16813/40000)⟩, ⟨127, true, (103351/250000)⟩, ⟨249, true, (325997/500000)⟩, ⟨157, true, (8321/50000)⟩, ⟨679, true, (181673/1000000)⟩, ⟨367, true, (315113/1000000)⟩, ⟨279, true, (278799/1000000)⟩, ⟨146, true, (3123/12500)⟩, ⟨69, true, (168239/1000000)⟩, ⟨38, true, (10687/100000)⟩, ⟨129, true, (35141/100000)⟩, ⟨149, false, (80561/200000)⟩, ⟨145, false, (80561/200000)⟩, ⟨249, false, (75030844719/100000000000)⟩, ⟨58, false, (217489/250000)⟩, ⟨35, false, (13266/15625)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (119439/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (119439/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 8, 9, 11, 13, 15, 16, 21, 22, 24, 25, 26, 28, 38, 40, 48, 49, 50, 53, 55, 56, 58, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [7, 6, 33, 34, 35, 12, 26], ⟨567, true, (21613/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [5, 0, 15, 32, 19, 24, 6], ⟨78, false, (27693/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [6, 1, 16, 33, 6], ⟨367, false, (21611/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [23, 4, 30, 31, 43, 42, 20], ⟨67, true, (110371/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [24, 5, 31, 32, 40, 15], ⟨247, true, (288413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [25, 6, 32, 33, 27, 24], ⟨279, false, (322711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [26, 7, 33, 34, 38, 15], ⟨347, true, (9397/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [27, 8, 34, 35, 23, 9], ⟨467, true, (152467/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (152467/1000000)⟩, ⟨347, true, (9397/40000)⟩, ⟨279, false, (322711/1000000)⟩, ⟨247, true, (288413/1000000)⟩, ⟨67, true, (110371/1000000)⟩, ⟨367, false, (21611/62500)⟩, ⟨78, false, (27693/50000)⟩, ⟨567, true, (21613/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [11, 47, 38], ⟨13, true, (9047/31250)⟩⟩, ⟨.polynomial 80, [12, 5, 23], ⟨37, true, (132247/250000)⟩⟩, ⟨.polynomial 81, [8, 6, 47], ⟨678, false, (350489/1000000)⟩⟩, ⟨.polynomial 50, [6, 26, 38], ⟨249, true, (165053/250000)⟩⟩, ⟨.polynomial 52, [46, 45, 18], ⟨129, true, (362199/1000000)⟩⟩, ⟨.polynomial 2, [6, 42, 40], ⟨349, true, (16837/40000)⟩⟩, ⟨.polynomial 3, [45, 28, 13], ⟨356, true, (258089/500000)⟩⟩, ⟨.polynomial 5, [43, 42, 16], ⟨149, true, (18283/50000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (18283/50000)⟩, ⟨356, true, (258089/500000)⟩, ⟨349, true, (16837/40000)⟩, ⟨129, true, (362199/1000000)⟩, ⟨249, true, (165053/250000)⟩, ⟨678, false, (350489/1000000)⟩, ⟨37, true, (132247/250000)⟩, ⟨13, true, (9047/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [8, 43, 29], ⟨469, true, (21357/50000)⟩⟩, ⟨.polynomial 83, [7, 54, 35, 13, 15], ⟨36, true, (2753/25000)⟩⟩, ⟨.polynomial 11, [50, 45, 4, 46, 38], ⟨347, true, (29383/125000)⟩⟩, ⟨.polynomial 84, [35, 46, 47, 2, 39], ⟨467, true, (156301/1000000)⟩⟩, ⟨.polynomial 15, [11, 4, 58, 52, 28], ⟨14, true, (10117/40000)⟩⟩, ⟨.polynomial 64, [3, 20, 17, 6, 18], ⟨56, true, (99589/500000)⟩⟩, ⟨.polynomial 85, [18, 22, 59, 36, 11], ⟨36, true, (120593/1000000)⟩⟩, ⟨.polynomial 86, [13, 22, 19, 54, 20], ⟨57, true, (195009/1000000)⟩⟩]
def state21 : List Endpoint := [⟨57, true, (195009/1000000)⟩, ⟨36, true, (120593/1000000)⟩, ⟨56, true, (99589/500000)⟩, ⟨14, true, (10117/40000)⟩, ⟨467, true, (156301/1000000)⟩, ⟨347, true, (29383/125000)⟩, ⟨36, true, (2753/25000)⟩, ⟨469, true, (21357/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨57, true, (195009/1000000)⟩, ⟨36, true, (120593/1000000)⟩, ⟨56, true, (99589/500000)⟩, ⟨14, true, (10117/40000)⟩, ⟨467, true, (156301/1000000)⟩, ⟨347, true, (29383/125000)⟩, ⟨356, true, (258089/500000)⟩, ⟨129, true, (362199/1000000)⟩, ⟨249, true, (165053/250000)⟩, ⟨279, false, (322711/1000000)⟩, ⟨367, false, (21611/62500)⟩, ⟨567, true, (21613/200000)⟩, ⟨179, true, (8983/50000)⟩, ⟨127, true, (103351/250000)⟩, ⟨145, false, (80561/200000)⟩, ⟨35, false, (13266/15625)⟩, ⟨29, false, (222665853813/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (119439/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 9, 11, 12, 18, 21, 23, 25, 34, 45, 48, 49, 50, 52, 55, 56, 57, 59, 63, 64] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [22, 12, 13, 17, 9], ⟨157, true, (170911/1000000)⟩⟩, ⟨.polynomial 87, [6, 12, 20, 5, 11], ⟨457, true, (115503/1000000)⟩⟩, ⟨.polynomial 88, [1, 26, 20, 4, 0, 25, 16], ⟨67, true, (112113/1000000)⟩⟩, ⟨.polynomial 70, [6, 24, 26, 11, 27, 10, 19], ⟨146, true, (66583/250000)⟩⟩, ⟨.polynomial 29, [10, 22, 15, 24, 23, 0, 18], ⟨367, true, (170441/500000)⟩⟩, ⟨.polynomial 89, [20, 5, 24], ⟨37, false, (112203/200000)⟩⟩, ⟨.polynomial 32, [0, 3, 1], ⟨36, false, (5401/50000)⟩⟩]
def state22 : List Endpoint := [⟨36, false, (5401/50000)⟩, ⟨37, false, (112203/200000)⟩, ⟨367, true, (170441/500000)⟩, ⟨146, true, (66583/250000)⟩, ⟨67, true, (112113/1000000)⟩, ⟨457, true, (115503/1000000)⟩, ⟨157, true, (170911/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  exact false_of_endpoints (index := areaIndex (0,3,6))
    (l := 8) (u := 0) (low := (120593/1000000)) (high := (5401/50000))
    hstate22 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  exact Stage2.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmpp
