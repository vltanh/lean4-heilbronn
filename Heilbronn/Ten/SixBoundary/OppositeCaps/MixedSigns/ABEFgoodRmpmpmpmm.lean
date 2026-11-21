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

/-! The scalar contradiction of the AB/EF route Rmpmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht6 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,8,1) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht14 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5214749611101/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5214749611101/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(1,[247, 179]), (-1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 3 4 1 7 9
def clause : Clause := [[(-1,[147, 239]), (-1,[179, 234]), (-1,[479, 123]), (1,[149, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (1,[179, 246]), (-1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 3 4 5 7
def clause : Clause := [[(1,[345, 679]), (-1,[457, 369]), (-1,[357, 469]), (-1,[347, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(1,[246, 569]), (-1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (1,[157, 249]), (-1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (7,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(1,[249, 579]), (-1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨9,3,4,1,6⟩
def clause : Clause := [[(-1,[349, 169]), (1,[139, 469]), (-1,[369, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(-1,[267, 139]), (1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 9 3 4 5 7
def clause : Clause := [[(1,[345, 279]), (-1,[457, 239]), (-1,[357, 249]), (-1,[347, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(1,[125, 267]), (-1,[256, 127]), (-1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [[(-1,[234, 467]), (-1,[246, 347]), (1,[247, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(1,[145, 467]), (-1,[456, 147]), (-1,[457, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨4,1,6,7,9⟩
def clause : Clause := [[(-1,[146, 479]), (-1,[147, 469]), (1,[149, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(1,[124, 179]), (-1,[127, 149]), (1,[129, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,4,7,9⟩
def clause : Clause := [[(-1,[46, 679]), (1,[67, 469]), (-1,[69, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,2,4,6⟩
def clause : Clause := [[(1,[27, 467]), (-1,[47, 267]), (-1,[67, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(-1,[27, 479]), (-1,[47, 279]), (1,[79, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(1,[47, 167]), (-1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    signed_clause hs C92.terms (by
      have h := p.upper_area.2
      norm_num [C92.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 52, 36], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 1, [2, 34, 30], ⟨179, false, (344911/1000000)⟩⟩, ⟨.polynomial 2, [74, 50, 73, 56, 13], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [61, 57, 60, 58, 11], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [0, 45, 64, 48, 10], ⟨235, true, (140331/1000000)⟩⟩, ⟨.polynomial 5, [65, 47, 63, 48, 20], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 6, [2, 40, 60, 50, 18], ⟨349, true, (73633/250000)⟩⟩, ⟨.polynomial 7, [63, 36, 61, 40, 8], ⟨247, true, (204611/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (204611/1000000)⟩, ⟨349, true, (73633/250000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (140331/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨247, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 37, 1, 41, 9], ⟨347, true, (16027/125000)⟩⟩, ⟨.polynomial 9, [4, 43, 60, 53, 21], ⟨359, true, (131727/1000000)⟩⟩, ⟨.polynomial 10, [51, 46, 50, 48, 17], ⟨157, true, (11843/100000)⟩⟩, ⟨.polynomial 11, [79, 43, 73, 54, 30], ⟨139, true, (787/5000)⟩⟩, ⟨.polynomial 12, [80, 40, 74, 53, 16], ⟨15, true, (1207/12500)⟩⟩, ⟨.polynomial 13, [69, 52, 63, 56, 27], ⟨146, true, (64219/500000)⟩⟩, ⟨.polynomial 14, [63, 43, 59, 47, 13], ⟨179, true, (25741/250000)⟩⟩, ⟨.polynomial 15, [12, 47, 77, 69, 33], ⟨129, true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (55607/500000)⟩, ⟨179, true, (25741/250000)⟩, ⟨146, true, (64219/500000)⟩, ⟨15, true, (1207/12500)⟩, ⟨139, true, (787/5000)⟩, ⟨157, true, (11843/100000)⟩, ⟨359, true, (131727/1000000)⟩, ⟨347, true, (16027/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 86, 0, 81, 70, 79, 27], ⟨69, true, (719/6250)⟩⟩, ⟨.polynomial 17, [61, 80, 55, 84, 58, 82, 23], ⟨56, true, (52809/500000)⟩⟩, ⟨.polynomial 18, [61, 79, 4, 84, 57, 82, 35], ⟨346, true, (52173/500000)⟩⟩, ⟨.polynomial 19, [52, 76, 4, 15, 48, 79, 20], ⟨237, true, (117767/1000000)⟩⟩, ⟨.polynomial 20, [53, 66, 49, 70, 52, 67, 18], ⟨246, true, (6269/50000)⟩⟩, ⟨.polynomial 21, [64, 67, 60, 75, 2, 5, 34], ⟨146, true, (3103/20000)⟩⟩, ⟨.polynomial 22, [60, 68, 0, 73, 59, 6, 32], ⟨156, true, (11439/100000)⟩⟩, ⟨.polynomial 23, [56, 13, 52, 64, 55, 63, 30], ⟨179, true, (70103/500000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (70103/500000)⟩, ⟨156, true, (11439/100000)⟩, ⟨146, true, (3103/20000)⟩, ⟨246, true, (6269/50000)⟩, ⟨237, true, (117767/1000000)⟩, ⟨346, true, (52173/500000)⟩, ⟨56, true, (52809/500000)⟩, ⟨69, true, (719/6250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 18, 85, 67, 88, 63, 45], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 25, [78, 13, 71, 66, 76, 64, 39], ⟨569, true, (12313/100000)⟩⟩, ⟨.polynomial 26, [58, 85, 10, 7, 80, 65, 37], ⟨369, true, (116479/1000000)⟩⟩, ⟨.polynomial 27, [61, 7, 78, 18, 81, 67, 39], ⟨379, true, (32251/200000)⟩⟩, ⟨.polynomial 28, [24, 5, 71, 81, 88, 65, 39], ⟨356, true, (29739/200000)⟩⟩, ⟨.polynomial 29, [25, 56, 83, 69, 86, 65, 34], ⟨257, true, (60563/500000)⟩⟩, ⟨.polynomial 30, [66, 3, 70, 61, 21, 4, 37], ⟨679, true, (46719/500000)⟩⟩, ⟨.polynomial 31, [98, 96, 12], ⟨34, true, (145173/500000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (145173/500000)⟩, ⟨679, true, (46719/500000)⟩, ⟨257, true, (60563/500000)⟩, ⟨356, true, (29739/200000)⟩, ⟨379, true, (32251/200000)⟩, ⟨369, true, (116479/1000000)⟩, ⟨569, true, (12313/100000)⟩, ⟨468, true, (14397/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [97, 93, 7], ⟨48, true, (37647/125000)⟩⟩, ⟨.polynomial 33, [92, 79, 6], ⟨239, true, (302479/1000000)⟩⟩, ⟨.polynomial 34, [26, 4, 70], ⟨245, true, (418737/1000000)⟩⟩, ⟨.polynomial 35, [27, 45, 64], ⟨279, false, (144721/250000)⟩⟩, ⟨.polynomial 36, [89, 82, 10], ⟨259, true, (30913/100000)⟩⟩, ⟨.polynomial 37, [84, 83, 6], ⟨279, true, (139719/500000)⟩⟩, ⟨.polynomial 38, [29, 78, 74], ⟨345, true, (39277/125000)⟩⟩, ⟨.polynomial 39, [30, 11, 68], ⟨349, true, (382471/1000000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (382471/1000000)⟩, ⟨345, true, (39277/125000)⟩, ⟨279, true, (139719/500000)⟩, ⟨259, true, (30913/100000)⟩, ⟨279, false, (144721/250000)⟩, ⟨245, true, (418737/1000000)⟩, ⟨239, true, (302479/1000000)⟩, ⟨48, true, (37647/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 73, 29], ⟨145, true, (30443/100000)⟩⟩, ⟨.polynomial 41, [74, 70, 17], ⟨149, true, (163103/500000)⟩⟩, ⟨.polynomial 42, [9, 67], ⟨248, true, (24509/250000)⟩⟩, ⟨.polynomial 43, [112, 7], ⟨29, true, (60561/500000)⟩⟩, ⟨.polynomial 44, [9, 46], ⟨258, true, (226271/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨134, false, (69557/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [70, 99, 28, 116, 14, 42, 7], ⟨346, true, (156893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 0, 112, 114, 34, 88, 6], ⟨156, true, (39379/250000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (39379/250000)⟩, ⟨346, true, (156893/1000000)⟩, ⟨134, false, (69557/100000)⟩, ⟨258, true, (226271/1000000)⟩, ⟨29, true, (60561/500000)⟩, ⟨248, true, (24509/250000)⟩, ⟨149, true, (163103/500000)⟩, ⟨145, true, (30443/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨156, true, (39379/250000)⟩, ⟨134, false, (69557/100000)⟩, ⟨258, true, (226271/1000000)⟩, ⟨29, true, (60561/500000)⟩, ⟨248, true, (24509/250000)⟩, ⟨149, true, (163103/500000)⟩, ⟨145, true, (30443/100000)⟩, ⟨349, true, (382471/1000000)⟩, ⟨345, true, (39277/125000)⟩, ⟨279, true, (139719/500000)⟩, ⟨259, true, (30913/100000)⟩, ⟨279, false, (144721/250000)⟩, ⟨245, true, (418737/1000000)⟩, ⟨239, true, (302479/1000000)⟩, ⟨48, true, (37647/125000)⟩, ⟨356, true, (29739/200000)⟩, ⟨379, true, (32251/200000)⟩, ⟨369, true, (116479/1000000)⟩, ⟨179, true, (70103/500000)⟩, ⟨146, true, (3103/20000)⟩, ⟨246, true, (6269/50000)⟩, ⟨56, true, (52809/500000)⟩, ⟨69, true, (719/6250)⟩, ⟨129, true, (55607/500000)⟩, ⟨139, true, (787/5000)⟩, ⟨347, true, (16027/125000)⟩, ⟨247, true, (204611/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 24, 26, 27, 30, 31, 32, 36, 39, 40, 42, 44, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 87, 88, 89, 90, 91, 94, 95, 98, 101, 102, 104, 106, 108, 109, 110, 111, 113, 115, 116, 118, 119, 121] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 15, 21, 79, 14, 65, 60], ⟨468, true, (32079/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 54, 76, 78, 84, 75, 74], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 64, 71, 0, 14, 10, 8], ⟨456, true, (80479/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 65, 72, 1, 74, 10, 8], ⟨469, true, (9649/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 66, 73, 2, 13, 20, 22], ⟨679, true, (162791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [46, 22, 72, 3, 87, 85, 81], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 25, 75, 26, 79, 71, 33], ⟨368, true, (94137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [45, 3, 74, 27, 45], ⟨246, false, (79507/200000)⟩⟩]
def state6 : List Endpoint := [⟨246, false, (79507/200000)⟩, ⟨368, true, (94137/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨679, true, (162791/1000000)⟩, ⟨469, true, (9649/25000)⟩, ⟨456, true, (80479/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨468, true, (32079/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [46, 4, 75, 28, 18, 67], ⟨569, true, (145991/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [46, 9, 78, 79, 37, 17, 75], ⟨346, true, (164067/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [21, 5, 77, 78, 36, 81], ⟨246, true, (28873/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 72, 74, 36, 9, 0, 81], ⟨267, true, (13161/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [47, 73, 75, 37, 25, 83, 22], ⟨279, true, (92179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [48, 74, 76, 38, 77, 19], ⟨157, true, (61317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [49, 75, 77, 39, 38, 19, 69], ⟨179, true, (35549/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 0, 71, 73, 93, 9, 37], ⟨67, true, (25221/250000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (25221/250000)⟩, ⟨179, true, (35549/250000)⟩, ⟨157, true, (61317/500000)⟩, ⟨279, true, (92179/250000)⟩, ⟨267, true, (13161/125000)⟩, ⟨246, true, (28873/200000)⟩, ⟨346, true, (164067/1000000)⟩, ⟨569, true, (145991/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,9, false⟩, [47, 1, 72, 74, 62, 92], ⟨79, false, (528987/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 2, 73, 75, 45, 91, 30], ⟨237, true, (5279/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [49, 3, 74, 76, 56, 41], ⟨279, false, (549941/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [50, 4, 75, 77, 85, 26], ⟨347, true, (7181/50000)⟩⟩, ⟨.polynomial 46, [25, 50], ⟨189, true, (50829/250000)⟩⟩, ⟨.polynomial 47, [102, 5, 9], ⟨27, true, (74793/250000)⟩⟩, ⟨.polynomial 48, [101, 16, 84], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 49, [101, 98, 22], ⟨48, true, (78579/250000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (78579/250000)⟩, ⟨13, true, (75493/250000)⟩, ⟨27, true, (74793/250000)⟩, ⟨189, true, (50829/250000)⟩, ⟨347, true, (7181/50000)⟩, ⟨279, false, (549941/1000000)⟩, ⟨237, true, (5279/31250)⟩, ⟨79, false, (528987/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [22, 93, 86], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 51, [23, 92, 42], ⟨239, true, (325451/1000000)⟩⟩, ⟨.polynomial 52, [96, 95, 26], ⟨125, true, (85879/250000)⟩⟩, ⟨.polynomial 53, [97, 94, 18], ⟨259, true, (331991/1000000)⟩⟩, ⟨.polynomial 54, [8, 91, 89], ⟨345, true, (16481/50000)⟩⟩, ⟨.polynomial 55, [9, 45, 85], ⟨349, true, (3183/8000)⟩⟩, ⟨.polynomial 56, [91, 88, 16], ⟨145, true, (154317/500000)⟩⟩, ⟨.polynomial 1, [89, 87, 16], ⟨149, true, (82049/250000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (82049/250000)⟩, ⟨145, true, (154317/500000)⟩, ⟨349, true, (3183/8000)⟩, ⟨345, true, (16481/50000)⟩, ⟨259, true, (331991/1000000)⟩, ⟨125, true, (85879/250000)⟩, ⟨239, true, (325451/1000000)⟩, ⟨123, true, (75493/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨149, true, (82049/250000)⟩, ⟨145, true, (154317/500000)⟩, ⟨349, true, (3183/8000)⟩, ⟨345, true, (16481/50000)⟩, ⟨259, true, (331991/1000000)⟩, ⟨125, true, (85879/250000)⟩, ⟨239, true, (325451/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (78579/250000)⟩, ⟨13, true, (75493/250000)⟩, ⟨27, true, (74793/250000)⟩, ⟨189, true, (50829/250000)⟩, ⟨279, false, (549941/1000000)⟩, ⟨237, true, (5279/31250)⟩, ⟨79, false, (528987/1000000)⟩, ⟨279, true, (92179/250000)⟩, ⟨267, true, (13161/125000)⟩, ⟨346, true, (164067/1000000)⟩, ⟨246, false, (79507/200000)⟩, ⟨368, true, (94137/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨469, true, (9649/25000)⟩, ⟨456, true, (80479/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨134, false, (69557/100000)⟩, ⟨258, true, (226271/1000000)⟩, ⟨29, true, (60561/500000)⟩, ⟨248, true, (24509/250000)⟩, ⟨245, true, (418737/1000000)⟩, ⟨247, true, (204611/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 20, 22, 24, 25, 26, 28, 29, 30, 33, 34, 35, 36, 44, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 110, 111, 113, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [71, 69, 6, 27, 37], ⟨234, true, (55019/500000)⟩⟩, ⟨.polynomial 57, [30, 67, 70, 17, 13], ⟨246, true, (16747/100000)⟩⟩, ⟨.polynomial 58, [73, 4, 8, 66, 45], ⟨389, true, (25481/250000)⟩⟩, ⟨.polynomial 8, [68, 58, 5, 60, 35], ⟨347, true, (73159/500000)⟩⟩, ⟨.polynomial 10, [67, 64, 66, 5, 40], ⟨157, true, (123329/1000000)⟩⟩, ⟨.polynomial 11, [14, 5, 78, 70, 39], ⟨14, true, (50647/250000)⟩⟩, ⟨.polynomial 11, [15, 6, 79, 71, 52], ⟨139, true, (185641/1000000)⟩⟩, ⟨.polynomial 12, [16, 61, 80, 70, 41], ⟨15, true, (12457/125000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (12457/125000)⟩, ⟨139, true, (185641/1000000)⟩, ⟨14, true, (50647/250000)⟩, ⟨157, true, (123329/1000000)⟩, ⟨347, true, (73159/500000)⟩, ⟨389, true, (25481/250000)⟩, ⟨246, true, (16747/100000)⟩, ⟨234, true, (55019/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [76, 29, 74, 30, 26], ⟨569, true, (165601/1000000)⟩⟩, ⟨.polynomial 15, [35, 9, 82, 78, 54], ⟨129, true, (62129/500000)⟩⟩, ⟨.polynomial 16, [10, 86, 0, 84, 79, 30, 49], ⟨69, true, (139833/1000000)⟩⟩, ⟨.polynomial 17, [14, 31, 12, 86, 74, 85, 35], ⟨56, true, (77353/500000)⟩⟩, ⟨.polynomial 60, [86, 37, 84, 40, 20, 80, 62], ⟨468, true, (1293/10000)⟩⟩, ⟨.polynomial 61, [16, 79, 71, 36, 15, 81, 31], ⟨359, true, (98661/500000)⟩⟩, ⟨.polynomial 23, [71, 0, 69, 77, 14, 76, 50], ⟨179, true, (79591/500000)⟩⟩, ⟨.polynomial 26, [15, 38, 5, 32, 84, 76, 54], ⟨369, true, (877/6250)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (877/6250)⟩, ⟨179, true, (79591/500000)⟩, ⟨359, true, (98661/500000)⟩, ⟨468, true, (1293/10000)⟩, ⟨56, true, (77353/500000)⟩, ⟨69, true, (139833/1000000)⟩, ⟨129, true, (62129/500000)⟩, ⟨569, true, (165601/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [74, 29, 20, 12, 85, 78, 56], ⟨379, true, (46677/250000)⟩⟩, ⟨.polynomial 62, [16, 8, 19, 85, 23, 39, 55], ⟨356, true, (182537/1000000)⟩⟩, ⟨.polynomial 29, [17, 71, 87, 80, 24, 78, 53], ⟨257, true, (127119/1000000)⟩⟩, ⟨.polynomial 63, [19, 38, 12, 6, 21, 71, 43], ⟨689, true, (132123/1000000)⟩⟩, ⟨.polynomial 32, [94, 92, 7], ⟨48, true, (3153/10000)⟩⟩, ⟨.polynomial 64, [93, 10, 1], ⟨89, true, (91239/250000)⟩⟩, ⟨.polynomial 33, [45, 88, 6], ⟨239, true, (87323/250000)⟩⟩, ⟨.polynomial 34, [52, 4, 83], ⟨245, true, (42473/100000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (42473/100000)⟩, ⟨239, true, (87323/250000)⟩, ⟨89, true, (91239/250000)⟩, ⟨48, true, (3153/10000)⟩, ⟨689, true, (132123/1000000)⟩, ⟨257, true, (127119/1000000)⟩, ⟨356, true, (182537/1000000)⟩, ⟨379, true, (46677/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [92, 90, 15], ⟨259, true, (351601/1000000)⟩⟩, ⟨.polynomial 38, [21, 87, 85], ⟨345, true, (166159/500000)⟩⟩, ⟨.polynomial 39, [22, 9, 81], ⟨349, true, (213013/500000)⟩⟩, ⟨.polynomial 40, [87, 84, 22], ⟨145, true, (309329/1000000)⟩⟩, ⟨.polynomial 41, [85, 83, 13], ⟨149, true, (172591/500000)⟩⟩, ⟨.polynomial 42, [8, 80], ⟨248, true, (51317/500000)⟩⟩, ⟨.polynomial 43, [40, 42], ⟨29, true, (17293/125000)⟩⟩, ⟨.polynomial 45, [3], ⟨134, false, (690671/1000000)⟩⟩]
def state13 : List Endpoint := [⟨134, false, (690671/1000000)⟩, ⟨29, true, (17293/125000)⟩, ⟨248, true, (51317/500000)⟩, ⟨149, true, (172591/500000)⟩, ⟨145, true, (309329/1000000)⟩, ⟨349, true, (213013/500000)⟩, ⟨345, true, (166159/500000)⟩, ⟨259, true, (351601/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [83, 30, 106, 108, 24, 37, 4], ⟨156, true, (10049/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 15, 21, 108, 12, 97, 92], ⟨468, true, (27859/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 95, 54, 109, 12, 31, 45], ⟨689, true, (6131/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 0, 24, 107, 113, 106, 12], ⟨236, true, (120193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 97, 103, 0, 12, 10, 8], ⟨456, true, (328829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 98, 104, 1, 106, 10, 8], ⟨469, true, (202863/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 99, 105, 2, 53, 21, 23], ⟨679, true, (96293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 23, 105, 3, 116, 48, 112], ⟨16, true, (118809/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (118809/1000000)⟩, ⟨679, true, (96293/500000)⟩, ⟨469, true, (202863/500000)⟩, ⟨456, true, (328829/1000000)⟩, ⟨236, true, (120193/1000000)⟩, ⟨689, true, (6131/40000)⟩, ⟨468, true, (27859/200000)⟩, ⟨156, true, (10049/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨16, true, (118809/1000000)⟩, ⟨679, true, (96293/500000)⟩, ⟨469, true, (202863/500000)⟩, ⟨456, true, (328829/1000000)⟩, ⟨236, true, (120193/1000000)⟩, ⟨689, true, (6131/40000)⟩, ⟨468, true, (27859/200000)⟩, ⟨156, true, (10049/62500)⟩, ⟨134, false, (690671/1000000)⟩, ⟨29, true, (17293/125000)⟩, ⟨248, true, (51317/500000)⟩, ⟨149, true, (172591/500000)⟩, ⟨145, true, (309329/1000000)⟩, ⟨349, true, (213013/500000)⟩, ⟨259, true, (351601/1000000)⟩, ⟨239, true, (87323/250000)⟩, ⟨379, true, (46677/250000)⟩, ⟨369, true, (877/6250)⟩, ⟨179, true, (79591/500000)⟩, ⟨56, true, (77353/500000)⟩, ⟨129, true, (62129/500000)⟩, ⟨15, true, (12457/125000)⟩, ⟨14, true, (50647/250000)⟩, ⟨347, true, (73159/500000)⟩, ⟨246, true, (16747/100000)⟩, ⟨234, true, (55019/500000)⟩, ⟨125, true, (85879/250000)⟩, ⟨123, true, (75493/250000)⟩, ⟨13, true, (75493/250000)⟩, ⟨279, false, (549941/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨267, true, (13161/125000)⟩, ⟨247, true, (204611/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 23, 24, 25, 28, 30, 32, 34, 36, 38, 39, 45, 47, 49, 52, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [41, 2, 67, 24, 41], ⟨246, false, (377769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [42, 3, 68, 25, 15, 60], ⟨569, true, (86311/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [31, 3, 69, 33, 27, 25, 15], ⟨346, true, (17667/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [42, 64, 66, 26, 31, 25, 24], ⟨17, true, (37529/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [43, 65, 67, 27, 31, 75, 30], ⟨127, true, (13649/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [44, 66, 68, 28, 9, 29, 74], ⟨267, true, (21961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 67, 69, 29, 21, 76, 20], ⟨279, true, (651/1600)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [46, 68, 70, 30, 71, 19], ⟨157, true, (123443/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (123443/1000000)⟩, ⟨279, true, (651/1600)⟩, ⟨267, true, (21961/200000)⟩, ⟨127, true, (13649/40000)⟩, ⟨17, true, (37529/250000)⟩, ⟨346, true, (17667/100000)⟩, ⟨569, true, (86311/500000)⟩, ⟨246, false, (377769/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 0, 66, 69, 83, 27, 8], ⟨67, true, (107467/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [44, 27, 65, 67, 34, 36, 24], ⟨237, true, (185569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [45, 28, 66, 68, 51, 30], ⟨279, false, (68457/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [46, 29, 67, 69, 77, 24], ⟨347, true, (121/800)⟩⟩, ⟨.polynomial 46, [23, 46], ⟨189, true, (215143/1000000)⟩⟩, ⟨.polynomial 47, [90, 4, 7], ⟨27, true, (4848/15625)⟩⟩, ⟨.polynomial 48, [90, 14, 76], ⟨13, true, (304809/1000000)⟩⟩, ⟨.polynomial 49, [90, 88, 21], ⟨48, true, (65059/200000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (65059/200000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨27, true, (4848/15625)⟩, ⟨189, true, (215143/1000000)⟩, ⟨347, true, (121/800)⟩, ⟨279, false, (68457/125000)⟩, ⟨237, true, (185569/1000000)⟩, ⟨67, true, (107467/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [20, 84, 78], ⟨123, true, (306193/1000000)⟩⟩, ⟨.polynomial 51, [21, 84, 34], ⟨239, true, (353513/1000000)⟩⟩, ⟨.polynomial 65, [50, 11, 74], ⟨249, true, (352243/500000)⟩⟩, ⟨.polynomial 65, [60, 12, 75], ⟨247, false, (18831/50000)⟩⟩, ⟨.polynomial 52, [89, 88, 27], ⟨125, true, (10837/31250)⟩⟩, ⟨.polynomial 53, [90, 88, 19], ⟨259, true, (179311/500000)⟩⟩, ⟨.polynomial 54, [10, 85, 83], ⟨345, true, (1349/4000)⟩⟩, ⟨.polynomial 55, [11, 39, 79], ⟨349, true, (215479/500000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (215479/500000)⟩, ⟨345, true, (1349/4000)⟩, ⟨259, true, (179311/500000)⟩, ⟨125, true, (10837/31250)⟩, ⟨247, false, (18831/50000)⟩, ⟨249, true, (352243/500000)⟩, ⟨239, true, (353513/1000000)⟩, ⟨123, true, (306193/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [85, 82, 16], ⟨145, true, (309443/1000000)⟩⟩, ⟨.polynomial 3, [97, 6, 7, 35, 65], ⟨234, true, (7259/62500)⟩⟩, ⟨.polynomial 57, [58, 93, 7, 20, 15], ⟨246, true, (35199/200000)⟩⟩, ⟨.polynomial 58, [99, 3, 9, 92, 73], ⟨389, true, (5527/50000)⟩⟩, ⟨.polynomial 7, [99, 84, 9, 86, 63], ⟨247, true, (12903/62500)⟩⟩, ⟨.polynomial 8, [95, 85, 5, 87, 64], ⟨347, true, (152113/1000000)⟩⟩, ⟨.polynomial 10, [94, 91, 93, 5, 69], ⟨157, true, (61731/500000)⟩⟩, ⟨.polynomial 12, [16, 86, 105, 95, 68], ⟨15, true, (100039/1000000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (100039/1000000)⟩, ⟨157, true, (61731/500000)⟩, ⟨347, true, (152113/1000000)⟩, ⟨247, true, (12903/62500)⟩, ⟨389, true, (5527/50000)⟩, ⟨246, true, (35199/200000)⟩, ⟨234, true, (7259/62500)⟩, ⟨145, true, (309443/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨15, true, (100039/1000000)⟩, ⟨157, true, (61731/500000)⟩, ⟨347, true, (152113/1000000)⟩, ⟨247, true, (12903/62500)⟩, ⟨389, true, (5527/50000)⟩, ⟨246, true, (35199/200000)⟩, ⟨234, true, (7259/62500)⟩, ⟨145, true, (309443/1000000)⟩, ⟨349, true, (215479/500000)⟩, ⟨345, true, (1349/4000)⟩, ⟨259, true, (179311/500000)⟩, ⟨125, true, (10837/31250)⟩, ⟨247, false, (18831/50000)⟩, ⟨249, true, (352243/500000)⟩, ⟨239, true, (353513/1000000)⟩, ⟨123, true, (306193/1000000)⟩, ⟨48, true, (65059/200000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨27, true, (4848/15625)⟩, ⟨189, true, (215143/1000000)⟩, ⟨279, false, (68457/125000)⟩, ⟨237, true, (185569/1000000)⟩, ⟨279, true, (651/1600)⟩, ⟨267, true, (21961/200000)⟩, ⟨127, true, (13649/40000)⟩, ⟨17, true, (37529/250000)⟩, ⟨346, true, (17667/100000)⟩, ⟨246, false, (377769/1000000)⟩, ⟨16, true, (118809/1000000)⟩, ⟨469, true, (202863/500000)⟩, ⟨456, true, (328829/1000000)⟩, ⟨236, true, (120193/1000000)⟩, ⟨689, true, (6131/40000)⟩, ⟨134, false, (690671/1000000)⟩, ⟨29, true, (17293/125000)⟩, ⟨149, true, (172591/500000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 40, 41, 43, 62, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [69, 29, 67, 30, 27], ⟨569, true, (90417/500000)⟩⟩, ⟨.polynomial 14, [25, 57, 23, 59, 13], ⟨179, true, (18473/100000)⟩⟩, ⟨.polynomial 15, [36, 37, 75, 15, 51], ⟨129, true, (67477/500000)⟩⟩, ⟨.polynomial 66, [17, 38, 0, 11, 45], ⟨139, true, (8223/40000)⟩⟩, ⟨.polynomial 17, [13, 32, 11, 79, 68, 78, 37], ⟨56, true, (158579/1000000)⟩⟩, ⟨.polynomial 67, [40, 80, 1, 79, 13, 33, 38], ⟨69, true, (148293/1000000)⟩⟩, ⟨.polynomial 26, [41, 37, 3, 32, 19, 68, 49], ⟨369, true, (29857/200000)⟩⟩, ⟨.polynomial 27, [66, 28, 17, 9, 20, 70, 51], ⟨379, true, (199023/1000000)⟩⟩]
def state19 : List Endpoint := [⟨379, true, (199023/1000000)⟩, ⟨369, true, (29857/200000)⟩, ⟨69, true, (148293/1000000)⟩, ⟨56, true, (158579/1000000)⟩, ⟨139, true, (8223/40000)⟩, ⟨129, true, (67477/500000)⟩, ⟨179, true, (18473/100000)⟩, ⟨569, true, (90417/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [14, 7, 16, 77, 22, 38, 50], ⟨356, true, (101157/500000)⟩⟩, ⟨.polynomial 29, [15, 64, 22, 72, 23, 70, 48], ⟨257, true, (8259/62500)⟩⟩, ⟨.polynomial 68, [86, 84, 15], ⟨24, true, (72399/200000)⟩⟩, ⟨.polynomial 69, [86, 5, 4], ⟨39, true, (195289/500000)⟩⟩, ⟨.polynomial 64, [84, 6, 44], ⟨89, true, (49321/125000)⟩⟩, ⟨.polynomial 33, [44, 80, 6], ⟨239, true, (181239/500000)⟩⟩, ⟨.polynomial 34, [17, 4, 75], ⟨245, true, (53949/125000)⟩⟩, ⟨.polynomial 35, [18, 37, 71], ⟨249, true, (706323/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (706323/1000000)⟩, ⟨245, true, (53949/125000)⟩, ⟨239, true, (181239/500000)⟩, ⟨89, true, (49321/125000)⟩, ⟨39, true, (195289/500000)⟩, ⟨24, true, (72399/200000)⟩, ⟨257, true, (8259/62500)⟩, ⟨356, true, (101157/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [85, 83, 15], ⟨259, true, (183417/500000)⟩⟩, ⟨.polynomial 38, [19, 80, 78], ⟨345, true, (338113/1000000)⟩⟩, ⟨.polynomial 39, [20, 10, 74], ⟨349, true, (55517/125000)⟩⟩, ⟨.polynomial 40, [80, 77, 20], ⟨145, true, (154731/500000)⟩⟩, ⟨.polynomial 41, [78, 58, 18], ⟨479, false, (253181/1000000)⟩⟩, ⟨.polynomial 41, [79, 77, 19], ⟨149, true, (37073/100000)⟩⟩, ⟨.polynomial 42, [38, 75], ⟨248, true, (105887/1000000)⟩⟩, ⟨.polynomial 43, [41, 43], ⟨29, true, (14417/100000)⟩⟩]
def state21 : List Endpoint := [⟨29, true, (14417/100000)⟩, ⟨248, true, (105887/1000000)⟩, ⟨149, true, (37073/100000)⟩, ⟨479, false, (253181/1000000)⟩, ⟨145, true, (154731/500000)⟩, ⟨349, true, (55517/125000)⟩, ⟨345, true, (338113/1000000)⟩, ⟨259, true, (183417/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [53, 62], ⟨146, true, (48791/250000)⟩⟩, ⟨.polynomial 71, [46, 37], ⟨234, true, (117251/1000000)⟩⟩, ⟨.polynomial 45, [6], ⟨134, false, (345269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [80, 32, 101, 103, 27, 38, 7], ⟨156, true, (80761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [81, 33, 102, 104, 53, 52, 86], ⟨167, true, (4407/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 20, 24, 104, 45, 94, 89], ⟨468, true, (73309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 92, 58, 105, 17, 34, 49], ⟨689, true, (82651/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 0, 25, 103, 109, 102, 17], ⟨236, true, (15199/125000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (15199/125000)⟩, ⟨689, true, (82651/500000)⟩, ⟨468, true, (73309/500000)⟩, ⟨167, true, (4407/31250)⟩, ⟨156, true, (80761/500000)⟩, ⟨134, false, (345269/500000)⟩, ⟨234, true, (117251/1000000)⟩, ⟨146, true, (48791/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (15199/125000)⟩, ⟨689, true, (82651/500000)⟩, ⟨468, true, (73309/500000)⟩, ⟨167, true, (4407/31250)⟩, ⟨156, true, (80761/500000)⟩, ⟨134, false, (345269/500000)⟩, ⟨234, true, (117251/1000000)⟩, ⟨146, true, (48791/250000)⟩, ⟨29, true, (14417/100000)⟩, ⟨248, true, (105887/1000000)⟩, ⟨149, true, (37073/100000)⟩, ⟨479, false, (253181/1000000)⟩, ⟨145, true, (154731/500000)⟩, ⟨349, true, (55517/125000)⟩, ⟨345, true, (338113/1000000)⟩, ⟨259, true, (183417/500000)⟩, ⟨249, true, (706323/1000000)⟩, ⟨245, true, (53949/125000)⟩, ⟨239, true, (181239/500000)⟩, ⟨39, true, (195289/500000)⟩, ⟨24, true, (72399/200000)⟩, ⟨257, true, (8259/62500)⟩, ⟨379, true, (199023/1000000)⟩, ⟨369, true, (29857/200000)⟩, ⟨69, true, (148293/1000000)⟩, ⟨129, true, (67477/500000)⟩, ⟨179, true, (18473/100000)⟩, ⟨347, true, (152113/1000000)⟩, ⟨247, true, (12903/62500)⟩, ⟨246, true, (35199/200000)⟩, ⟨123, true, (306193/1000000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨279, false, (68457/125000)⟩, ⟨279, true, (651/1600)⟩, ⟨267, true, (21961/200000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 29, 30, 34, 35, 37, 47, 49, 52, 54, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [45, 60, 66, 0, 17, 14, 12], ⟨456, true, (82677/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 61, 67, 1, 17, 14, 11], ⟨469, true, (214181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 62, 68, 2, 35, 24, 28], ⟨679, true, (109023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 26, 68, 3, 78, 34, 74], ⟨16, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [45, 2, 69, 33, 45], ⟨246, false, (355133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [46, 3, 70, 34, 20, 62], ⟨569, true, (189147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [47, 60, 39, 34, 26, 54], ⟨47, false, (322241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [48, 61, 40, 35, 32, 17], ⟨179, true, (93207/500000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (93207/500000)⟩, ⟨47, false, (322241/1000000)⟩, ⟨569, true, (189147/1000000)⟩, ⟨246, false, (355133/1000000)⟩, ⟨16, true, (2979/25000)⟩, ⟨679, true, (109023/500000)⟩, ⟨469, true, (214181/500000)⟩, ⟨456, true, (82677/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [40, 5, 73, 42, 36, 24], ⟨246, true, (7067/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [41, 6, 74, 43, 15, 36, 22], ⟨346, true, (188711/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [42, 7, 75, 44, 52, 66, 20], ⟨146, false, (14431/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [43, 8, 76, 45, 52, 22], ⟨469, false, (59491/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 71, 73, 39, 12, 3, 79], ⟨267, true, (55779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [52, 72, 74, 40, 31, 29, 28], ⟨279, true, (26281/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [53, 73, 75, 41, 76, 26], ⟨157, true, (24693/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [52, 7, 69, 71, 21, 45, 33], ⟨237, true, (24163/125000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (24163/125000)⟩, ⟨157, true, (24693/200000)⟩, ⟨279, true, (26281/62500)⟩, ⟨267, true, (55779/500000)⟩, ⟨469, false, (59491/100000)⟩, ⟨146, false, (14431/31250)⟩, ⟨346, true, (188711/1000000)⟩, ⟨246, true, (7067/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [53, 8, 70, 72, 84, 32], ⟨247, true, (206769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [54, 9, 71, 73, 58, 42], ⟨279, false, (272891/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 10, 72, 74, 82, 31], ⟨347, true, (77211/500000)⟩⟩, ⟨.polynomial 48, [92, 15, 79], ⟨13, true, (7629/25000)⟩⟩, ⟨.polynomial 49, [92, 90, 22], ⟨48, true, (166309/500000)⟩⟩, ⟨.polynomial 72, [17, 91, 73], ⟨18, true, (7629/25000)⟩⟩, ⟨.polynomial 73, [92, 46, 23], ⟨89, true, (81319/200000)⟩⟩, ⟨.polynomial 50, [23, 89, 83], ⟨123, true, (38449/125000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (38449/125000)⟩, ⟨89, true, (81319/200000)⟩, ⟨18, true, (7629/25000)⟩, ⟨48, true, (166309/500000)⟩, ⟨13, true, (7629/25000)⟩, ⟨347, true, (77211/500000)⟩, ⟨279, false, (272891/500000)⟩, ⟨247, true, (206769/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [24, 89, 47], ⟨239, true, (363877/1000000)⟩⟩, ⟨.polynomial 65, [8, 11, 79], ⟨249, true, (144053/200000)⟩⟩, ⟨.polynomial 65, [67, 12, 80], ⟨247, false, (362999/1000000)⟩⟩, ⟨.polynomial 52, [94, 93, 31], ⟨125, true, (173761/500000)⟩⟩, ⟨.polynomial 53, [95, 93, 22], ⟨259, true, (375147/1000000)⟩⟩, ⟨.polynomial 74, [95, 16, 32], ⟨127, true, (172791/500000)⟩⟩, ⟨.polynomial 75, [17, 95, 27], ⟨279, true, (105651/250000)⟩⟩, ⟨.polynomial 54, [12, 92, 90], ⟨345, true, (170211/500000)⟩⟩]
def state26 : List Endpoint := [⟨345, true, (170211/500000)⟩, ⟨279, true, (105651/250000)⟩, ⟨127, true, (172791/500000)⟩, ⟨259, true, (375147/1000000)⟩, ⟨125, true, (173761/500000)⟩, ⟨247, false, (362999/1000000)⟩, ⟨249, true, (144053/200000)⟩, ⟨239, true, (363877/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [13, 54, 86], ⟨349, true, (89289/200000)⟩⟩, ⟨.polynomial 56, [92, 89, 18], ⟨145, true, (61893/200000)⟩⟩, ⟨.polynomial 1, [90, 88, 26], ⟨149, true, (186207/500000)⟩⟩, ⟨.polynomial 3, [104, 9, 10, 44, 75], ⟨234, true, (60191/500000)⟩⟩, ⟨.polynomial 57, [19, 101, 10, 23, 18], ⟨246, true, (36491/200000)⟩⟩, ⟨.polynomial 5, [13, 100, 106, 101, 83], ⟨138, true, (5249/50000)⟩⟩, ⟨.polynomial 58, [107, 5, 13, 101, 84], ⟨389, true, (114183/1000000)⟩⟩, ⟨.polynomial 76, [7, 1, 102, 101, 44], ⟨358, true, (110663/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (110663/1000000)⟩, ⟨389, true, (114183/1000000)⟩, ⟨138, true, (5249/50000)⟩, ⟨246, true, (36491/200000)⟩, ⟨234, true, (60191/500000)⟩, ⟨149, true, (186207/500000)⟩, ⟨145, true, (61893/200000)⟩, ⟨349, true, (89289/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨358, true, (110663/1000000)⟩, ⟨389, true, (114183/1000000)⟩, ⟨246, true, (36491/200000)⟩, ⟨234, true, (60191/500000)⟩, ⟨149, true, (186207/500000)⟩, ⟨145, true, (61893/200000)⟩, ⟨349, true, (89289/200000)⟩, ⟨345, true, (170211/500000)⟩, ⟨279, true, (105651/250000)⟩, ⟨127, true, (172791/500000)⟩, ⟨259, true, (375147/1000000)⟩, ⟨125, true, (173761/500000)⟩, ⟨247, false, (362999/1000000)⟩, ⟨249, true, (144053/200000)⟩, ⟨239, true, (363877/1000000)⟩, ⟨123, true, (38449/125000)⟩, ⟨89, true, (81319/200000)⟩, ⟨18, true, (7629/25000)⟩, ⟨48, true, (166309/500000)⟩, ⟨13, true, (7629/25000)⟩, ⟨279, false, (272891/500000)⟩, ⟨237, true, (24163/125000)⟩, ⟨267, true, (55779/500000)⟩, ⟨469, false, (59491/100000)⟩, ⟨146, false, (14431/31250)⟩, ⟨346, true, (188711/1000000)⟩, ⟨47, false, (322241/1000000)⟩, ⟨246, false, (355133/1000000)⟩, ⟨16, true, (2979/25000)⟩, ⟨679, true, (109023/500000)⟩, ⟨469, true, (214181/500000)⟩, ⟨456, true, (82677/250000)⟩, ⟨236, true, (15199/125000)⟩, ⟨689, true, (82651/500000)⟩, ⟨134, false, (345269/500000)⟩, ⟨146, true, (48791/250000)⟩, ⟨29, true, (14417/100000)⟩, ⟨39, true, (195289/500000)⟩, ⟨257, true, (8259/62500)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 29, 30, 33, 35, 36, 37, 38, 39, 40, 41, 45, 47, 48, 59, 61, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [71, 57, 13, 59, 41], ⟨247, true, (52303/250000)⟩⟩, ⟨.polynomial 8, [68, 58, 7, 60, 42], ⟨347, true, (77413/500000)⟩⟩, ⟨.polynomial 59, [72, 32, 70, 33, 29], ⟨569, true, (9939/50000)⟩⟩, ⟨.polynomial 14, [12, 60, 11, 62, 15], ⟨179, true, (24601/125000)⟩⟩, ⟨.polynomial 15, [40, 8, 78, 17, 55], ⟨129, true, (4493/31250)⟩⟩, ⟨.polynomial 66, [19, 9, 0, 11, 49], ⟨139, true, (712/3125)⟩⟩, ⟨.polynomial 17, [13, 34, 11, 82, 71, 81, 40], ⟨56, true, (159331/1000000)⟩⟩, ⟨.polynomial 67, [11, 83, 1, 82, 13, 35, 41], ⟨69, true, (157879/1000000)⟩⟩]
def state28 : List Endpoint := [⟨69, true, (157879/1000000)⟩, ⟨56, true, (159331/1000000)⟩, ⟨139, true, (712/3125)⟩, ⟨129, true, (4493/31250)⟩, ⟨179, true, (24601/125000)⟩, ⟨569, true, (9939/50000)⟩, ⟨347, true, (77413/500000)⟩, ⟨247, true, (52303/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [13, 76, 43, 18, 39, 3, 52], ⟨156, true, (34123/200000)⟩⟩, ⟨.polynomial 26, [13, 41, 4, 34, 22, 72, 54], ⟨369, true, (159041/1000000)⟩⟩, ⟨.polynomial 27, [70, 31, 20, 8, 23, 74, 56], ⟨379, true, (20731/100000)⟩⟩, ⟨.polynomial 77, [89, 41, 6, 86, 85, 13, 35], ⟨29, true, (151967/1000000)⟩⟩, ⟨.polynomial 78, [31, 42, 6, 87, 86, 37, 64], ⟨146, true, (201897/1000000)⟩⟩, ⟨.polynomial 79, [32, 70, 87, 11, 50, 72, 39], ⟨139, true, (61369/250000)⟩⟩, ⟨.polynomial 80, [31, 71, 30, 73, 88, 72, 40], ⟨189, true, (46451/200000)⟩⟩, ⟨.polynomial 81, [26, 72, 24, 75, 53, 19, 59], ⟨157, true, (16211/125000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (16211/125000)⟩, ⟨189, true, (46451/200000)⟩, ⟨139, true, (61369/250000)⟩, ⟨146, true, (201897/1000000)⟩, ⟨29, true, (151967/1000000)⟩, ⟨379, true, (20731/100000)⟩, ⟨369, true, (159041/1000000)⟩, ⟨156, true, (34123/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [19, 13, 22, 86, 30, 47, 60], ⟨356, true, (52991/250000)⟩⟩, ⟨.polynomial 29, [20, 73, 30, 81, 31, 79, 59], ⟨257, true, (33891/250000)⟩⟩, ⟨.polynomial 68, [95, 93, 20], ⟨24, true, (73691/200000)⟩⟩, ⟨.polynomial 69, [95, 11, 9], ⟨39, true, (1281/3125)⟩⟩, ⟨.polynomial 64, [93, 12, 53], ⟨89, true, (416181/1000000)⟩⟩, ⟨.polynomial 33, [53, 89, 11], ⟨239, true, (373633/1000000)⟩⟩, ⟨.polynomial 34, [21, 4, 84], ⟨245, true, (27361/62500)⟩⟩, ⟨.polynomial 82, [25, 92, 10], ⟨124, true, (59669/125000)⟩⟩]
def state30 : List Endpoint := [⟨124, true, (59669/125000)⟩, ⟨245, true, (27361/62500)⟩, ⟨239, true, (373633/1000000)⟩, ⟨89, true, (416181/1000000)⟩, ⟨39, true, (1281/3125)⟩, ⟨24, true, (73691/200000)⟩, ⟨257, true, (33891/250000)⟩, ⟨356, true, (52991/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [68, 32, 81], ⟨247, false, (360891/1000000)⟩⟩, ⟨.polynomial 35, [24, 33, 82], ⟨249, true, (45301/62500)⟩⟩, ⟨.polynomial 83, [96, 95, 17], ⟨125, true, (71323/200000)⟩⟩, ⟨.polynomial 36, [97, 95, 24], ⟨259, true, (19239/50000)⟩⟩, ⟨.polynomial 38, [26, 92, 90], ⟨345, true, (170413/500000)⟩⟩, ⟨.polynomial 39, [27, 18, 86], ⟨349, true, (14223/31250)⟩⟩, ⟨.polynomial 40, [92, 89, 14], ⟨145, true, (39461/125000)⟩⟩, ⟨.polynomial 41, [90, 72, 27], ⟨479, false, (241103/1000000)⟩⟩]
def state31 : List Endpoint := [⟨479, false, (241103/1000000)⟩, ⟨145, true, (39461/125000)⟩, ⟨349, true, (14223/31250)⟩, ⟨345, true, (170413/500000)⟩, ⟨259, true, (19239/50000)⟩, ⟨125, true, (71323/200000)⟩, ⟨249, true, (45301/62500)⟩, ⟨247, false, (360891/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [91, 89, 28], ⟨149, true, (47851/125000)⟩⟩, ⟨.polynomial 84, [0, 56], ⟨169, true, (160191/1000000)⟩⟩, ⟨.polynomial 70, [64, 75], ⟨146, true, (206053/1000000)⟩⟩, ⟨.polynomial 85, [64, 75], ⟨167, true, (14453/100000)⟩⟩, ⟨.polynomial 71, [57, 11], ⟨234, true, (12511/100000)⟩⟩, ⟨.polynomial 45, [6], ⟨134, false, (85539/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [92, 21, 31, 114, 56, 104, 99], ⟨468, true, (150947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 102, 67, 115, 18, 40, 24], ⟨689, true, (1387/8000)⟩⟩]
def state32 : List Endpoint := [⟨689, true, (1387/8000)⟩, ⟨468, true, (150947/1000000)⟩, ⟨134, false, (85539/125000)⟩, ⟨234, true, (12511/100000)⟩, ⟨167, true, (14453/100000)⟩, ⟨146, true, (206053/1000000)⟩, ⟨169, true, (160191/1000000)⟩, ⟨149, true, (47851/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨689, true, (1387/8000)⟩, ⟨468, true, (150947/1000000)⟩, ⟨134, false, (85539/125000)⟩, ⟨234, true, (12511/100000)⟩, ⟨167, true, (14453/100000)⟩, ⟨146, true, (206053/1000000)⟩, ⟨169, true, (160191/1000000)⟩, ⟨149, true, (47851/125000)⟩, ⟨479, false, (241103/1000000)⟩, ⟨145, true, (39461/125000)⟩, ⟨349, true, (14223/31250)⟩, ⟨345, true, (170413/500000)⟩, ⟨259, true, (19239/50000)⟩, ⟨125, true, (71323/200000)⟩, ⟨249, true, (45301/62500)⟩, ⟨124, true, (59669/125000)⟩, ⟨245, true, (27361/62500)⟩, ⟨239, true, (373633/1000000)⟩, ⟨39, true, (1281/3125)⟩, ⟨24, true, (73691/200000)⟩, ⟨257, true, (33891/250000)⟩, ⟨139, true, (61369/250000)⟩, ⟨29, true, (151967/1000000)⟩, ⟨379, true, (20731/100000)⟩, ⟨369, true, (159041/1000000)⟩, ⟨69, true, (157879/1000000)⟩, ⟨129, true, (4493/31250)⟩, ⟨179, true, (24601/125000)⟩, ⟨347, true, (77413/500000)⟩, ⟨247, true, (52303/250000)⟩, ⟨358, true, (110663/1000000)⟩, ⟨389, true, (114183/1000000)⟩, ⟨246, true, (36491/200000)⟩, ⟨279, true, (105651/250000)⟩, ⟨123, true, (38449/125000)⟩, ⟨13, true, (7629/25000)⟩, ⟨279, false, (272891/500000)⟩, ⟨267, true, (55779/500000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 26, 28, 29, 30, 32, 35, 36, 38, 39, 40, 41, 42, 48, 55, 59, 60, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 0, 25, 71, 77, 70, 17], ⟨236, true, (15347/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 63, 69, 0, 17, 12, 10], ⟨456, true, (336433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 64, 70, 1, 16, 12, 9], ⟨469, true, (55149/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 65, 71, 2, 36, 26, 30], ⟨679, true, (46021/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 28, 71, 3, 80, 39, 76], ⟨16, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [50, 66, 25, 34, 75, 70, 35], ⟨378, true, (19671/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [49, 3, 73, 38, 49], ⟨246, false, (342303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [50, 4, 74, 39, 19, 66], ⟨569, true, (4071/20000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (4071/20000)⟩, ⟨246, false, (342303/1000000)⟩, ⟨378, true, (19671/200000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨679, true, (46021/200000)⟩, ⟨469, true, (55149/125000)⟩, ⟨456, true, (336433/1000000)⟩, ⟨236, true, (15347/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [51, 64, 41, 37, 27, 58], ⟨47, false, (153247/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [52, 65, 42, 38, 35, 16], ⟨179, true, (199827/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [46, 6, 77, 47, 39, 24], ⟨246, true, (183801/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [47, 7, 78, 48, 14, 39, 21], ⟨346, true, (19763/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [48, 8, 79, 49, 82, 6, 43], ⟨368, true, (49121/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [49, 9, 80, 50, 57, 71, 20], ⟨146, false, (453893/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [50, 10, 81, 51, 57, 22], ⟨469, false, (58907/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 76, 78, 43, 14, 4, 84], ⟨267, true, (28233/250000)⟩⟩]
def state34 : List Endpoint := [⟨267, true, (28233/250000)⟩, ⟨469, false, (58907/100000)⟩, ⟨146, false, (453893/1000000)⟩, ⟨368, true, (49121/500000)⟩, ⟨346, true, (19763/100000)⟩, ⟨246, true, (183801/1000000)⟩, ⟨179, true, (199827/1000000)⟩, ⟨47, false, (153247/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [58, 77, 79, 44, 33, 30, 28], ⟨279, true, (217377/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [57, 7, 73, 75, 20, 51, 34], ⟨237, true, (200609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [58, 8, 74, 76, 33, 32], ⟨247, true, (26323/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [59, 9, 75, 77, 62, 45], ⟨279, false, (544237/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [60, 10, 76, 78, 86, 30], ⟨347, true, (156349/1000000)⟩⟩, ⟨.polynomial 48, [95, 16, 83], ⟨13, true, (305203/1000000)⟩⟩, ⟨.polynomial 49, [95, 93, 23], ⟨48, true, (336947/1000000)⟩⟩, ⟨.polynomial 72, [18, 94, 77], ⟨18, true, (305203/1000000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (305203/1000000)⟩, ⟨48, true, (336947/1000000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨347, true, (156349/1000000)⟩, ⟨279, false, (544237/1000000)⟩, ⟨247, true, (26323/125000)⟩, ⟨237, true, (200609/1000000)⟩, ⟨279, true, (217377/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 73, [95, 49, 24], ⟨89, true, (212127/500000)⟩⟩, ⟨.polynomial 50, [24, 93, 87], ⟨123, true, (38597/125000)⟩⟩, ⟨.polynomial 51, [25, 93, 50], ⟨239, true, (374817/1000000)⟩⟩, ⟨.polynomial 86, [16, 95, 32], ⟨124, true, (241427/500000)⟩⟩, ⟨.polynomial 65, [9, 11, 84], ⟨249, true, (369169/500000)⟩⟩, ⟨.polynomial 65, [72, 12, 85], ⟨247, false, (348741/1000000)⟩⟩, ⟨.polynomial 53, [99, 97, 22], ⟨259, true, (7791/20000)⟩⟩, ⟨.polynomial 74, [99, 15, 35], ⟨127, true, (175231/500000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (175231/500000)⟩, ⟨259, true, (7791/20000)⟩, ⟨247, false, (348741/1000000)⟩, ⟨249, true, (369169/500000)⟩, ⟨124, true, (241427/500000)⟩, ⟨239, true, (374817/1000000)⟩, ⟨123, true, (38597/125000)⟩, ⟨89, true, (212127/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 75, [16, 99, 28], ⟨279, true, (436037/1000000)⟩⟩, ⟨.polynomial 75, [13, 17, 100], ⟨679, false, (67661/200000)⟩⟩, ⟨.polynomial 54, [13, 97, 95], ⟨345, true, (342349/1000000)⟩⟩, ⟨.polynomial 55, [14, 58, 91], ⟨349, true, (456659/1000000)⟩⟩, ⟨.polynomial 1, [94, 92, 26], ⟨149, true, (385827/1000000)⟩⟩, ⟨.polynomial 57, [18, 104, 8, 21, 17], ⟨246, true, (189193/1000000)⟩⟩, ⟨.polynomial 5, [12, 103, 108, 104, 86], ⟨138, true, (105147/1000000)⟩⟩, ⟨.polynomial 58, [109, 3, 12, 104, 87], ⟨389, true, (29291/250000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (29291/250000)⟩, ⟨138, true, (105147/1000000)⟩, ⟨246, true, (189193/1000000)⟩, ⟨149, true, (385827/1000000)⟩, ⟨349, true, (456659/1000000)⟩, ⟨345, true, (342349/1000000)⟩, ⟨679, false, (67661/200000)⟩, ⟨279, true, (436037/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨389, true, (29291/250000)⟩, ⟨138, true, (105147/1000000)⟩, ⟨246, true, (189193/1000000)⟩, ⟨149, true, (385827/1000000)⟩, ⟨349, true, (456659/1000000)⟩, ⟨345, true, (342349/1000000)⟩, ⟨679, false, (67661/200000)⟩, ⟨279, true, (436037/1000000)⟩, ⟨127, true, (175231/500000)⟩, ⟨259, true, (7791/20000)⟩, ⟨247, false, (348741/1000000)⟩, ⟨249, true, (369169/500000)⟩, ⟨124, true, (241427/500000)⟩, ⟨239, true, (374817/1000000)⟩, ⟨89, true, (212127/500000)⟩, ⟨18, true, (305203/1000000)⟩, ⟨48, true, (336947/1000000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨279, false, (544237/1000000)⟩, ⟨237, true, (200609/1000000)⟩, ⟨267, true, (28233/250000)⟩, ⟨469, false, (58907/100000)⟩, ⟨146, false, (453893/1000000)⟩, ⟨368, true, (49121/500000)⟩, ⟨346, true, (19763/100000)⟩, ⟨47, false, (153247/500000)⟩, ⟨246, false, (342303/1000000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨679, true, (46021/200000)⟩, ⟨469, true, (55149/125000)⟩, ⟨456, true, (336433/1000000)⟩, ⟨236, true, (15347/125000)⟩, ⟨468, true, (150947/1000000)⟩, ⟨134, false, (85539/125000)⟩, ⟨234, true, (12511/100000)⟩, ⟨167, true, (14453/100000)⟩, ⟨146, true, (206053/1000000)⟩, ⟨169, true, (160191/1000000)⟩, ⟨145, true, (39461/125000)⟩, ⟨125, true, (71323/200000)⟩, ⟨39, true, (1281/3125)⟩, ⟨257, true, (33891/250000)⟩, ⟨139, true, (61369/250000)⟩, ⟨29, true, (151967/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 31, 33, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 49, 53, 58, 60, 61, 62, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [5, 1, 71, 70, 33], ⟨358, true, (112049/1000000)⟩⟩, ⟨.polynomial 7, [13, 63, 12, 65, 47], ⟨247, true, (213917/1000000)⟩⟩, ⟨.polynomial 8, [74, 64, 6, 66, 48], ⟨347, true, (19577/125000)⟩⟩, ⟨.polynomial 59, [77, 32, 76, 33, 29], ⟨569, true, (26409/125000)⟩⟩, ⟨.polynomial 87, [24, 41, 77, 39, 10], ⟨126, true, (18641/200000)⟩⟩, ⟨.polynomial 14, [13, 67, 12, 69, 15], ⟨179, true, (104869/500000)⟩⟩, ⟨.polynomial 15, [49, 9, 83, 17, 62], ⟨129, true, (75833/500000)⟩⟩, ⟨.polynomial 17, [12, 34, 45, 86, 77, 85, 40], ⟨56, true, (2531/15625)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (2531/15625)⟩, ⟨129, true, (75833/500000)⟩, ⟨179, true, (104869/500000)⟩, ⟨126, true, (18641/200000)⟩, ⟨569, true, (26409/125000)⟩, ⟨347, true, (19577/125000)⟩, ⟨247, true, (213917/1000000)⟩, ⟨358, true, (112049/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 67, [11, 87, 50, 86, 12, 35, 41], ⟨69, true, (165343/1000000)⟩⟩, ⟨.polynomial 22, [47, 82, 45, 18, 39, 2, 58], ⟨156, true, (183289/1000000)⟩⟩, ⟨.polynomial 26, [13, 41, 3, 34, 21, 78, 60], ⟨369, true, (166583/1000000)⟩⟩, ⟨.polynomial 27, [76, 30, 20, 8, 22, 80, 62], ⟨379, true, (214973/1000000)⟩⟩, ⟨.polynomial 77, [93, 41, 5, 90, 89, 14, 34], ⟨29, true, (160237/1000000)⟩⟩, ⟨.polynomial 78, [30, 42, 55, 91, 90, 37, 70], ⟨146, true, (104763/500000)⟩⟩, ⟨.polynomial 79, [31, 76, 91, 11, 54, 78, 39], ⟨139, true, (264513/1000000)⟩⟩, ⟨.polynomial 80, [30, 77, 29, 79, 92, 78, 40], ⟨189, true, (249559/1000000)⟩⟩]
def state39 : List Endpoint := [⟨189, true, (249559/1000000)⟩, ⟨139, true, (264513/1000000)⟩, ⟨146, true, (104763/500000)⟩, ⟨29, true, (160237/1000000)⟩, ⟨379, true, (214973/1000000)⟩, ⟨369, true, (166583/1000000)⟩, ⟨156, true, (183289/1000000)⟩, ⟨69, true, (165343/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 81, [55, 78, 24, 81, 57, 19, 65], ⟨157, true, (67349/500000)⟩⟩, ⟨.polynomial 62, [51, 13, 21, 91, 30, 47, 66], ⟨356, true, (222479/1000000)⟩⟩, ⟨.polynomial 29, [52, 79, 29, 87, 31, 85, 65], ⟨257, true, (139361/1000000)⟩⟩, ⟨.polynomial 63, [22, 42, 4, 51, 23, 79, 52], ⟨689, true, (87899/500000)⟩⟩, ⟨.polynomial 68, [100, 98, 22], ⟨24, true, (375193/1000000)⟩⟩, ⟨.polynomial 69, [100, 12, 10], ⟨39, true, (212463/500000)⟩⟩, ⟨.polynomial 64, [98, 13, 2], ⟨89, true, (434141/1000000)⟩⟩, ⟨.polynomial 88, [54, 18, 91], ⟨123, true, (308981/1000000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (308981/1000000)⟩, ⟨89, true, (434141/1000000)⟩, ⟨39, true, (212463/500000)⟩, ⟨24, true, (375193/1000000)⟩, ⟨689, true, (87899/500000)⟩, ⟨257, true, (139361/1000000)⟩, ⟨356, true, (222479/1000000)⟩, ⟨157, true, (67349/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨123, true, (308981/1000000)⟩, ⟨89, true, (434141/1000000)⟩, ⟨39, true, (212463/500000)⟩, ⟨24, true, (375193/1000000)⟩, ⟨257, true, (139361/1000000)⟩, ⟨356, true, (222479/1000000)⟩, ⟨157, true, (67349/500000)⟩, ⟨189, true, (249559/1000000)⟩, ⟨139, true, (264513/1000000)⟩, ⟨146, true, (104763/500000)⟩, ⟨29, true, (160237/1000000)⟩, ⟨379, true, (214973/1000000)⟩, ⟨369, true, (166583/1000000)⟩, ⟨156, true, (183289/1000000)⟩, ⟨69, true, (165343/1000000)⟩, ⟨56, true, (2531/15625)⟩, ⟨129, true, (75833/500000)⟩, ⟨179, true, (104869/500000)⟩, ⟨126, true, (18641/200000)⟩, ⟨569, true, (26409/125000)⟩, ⟨347, true, (19577/125000)⟩, ⟨247, true, (213917/1000000)⟩, ⟨358, true, (112049/1000000)⟩, ⟨389, true, (29291/250000)⟩, ⟨246, true, (189193/1000000)⟩, ⟨279, true, (436037/1000000)⟩, ⟨48, true, (336947/1000000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨279, false, (544237/1000000)⟩, ⟨237, true, (200609/1000000)⟩, ⟨267, true, (28233/250000)⟩, ⟨469, false, (58907/100000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨679, true, (46021/200000)⟩, ⟨469, true, (55149/125000)⟩, ⟨236, true, (15347/125000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 31, 40, 41, 42, 43, 44, 45, 51, 52, 53, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 33, [35, 65, 12], ⟨239, true, (382359/1000000)⟩⟩, ⟨.polynomial 34, [22, 5, 60], ⟨245, true, (223139/500000)⟩⟩, ⟨.polynomial 82, [26, 20, 11], ⟨124, true, (122981/250000)⟩⟩, ⟨.polynomial 35, [44, 28, 57], ⟨247, false, (173729/500000)⟩⟩, ⟨.polynomial 35, [25, 29, 58], ⟨249, true, (371477/500000)⟩⟩, ⟨.polynomial 35, [26, 46, 30], ⟨479, false, (226541/1000000)⟩⟩, ⟨.polynomial 83, [72, 24, 19], ⟨125, true, (184747/500000)⟩⟩, ⟨.polynomial 36, [73, 72, 26], ⟨259, true, (49659/125000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (49659/125000)⟩, ⟨125, true, (184747/500000)⟩, ⟨479, false, (226541/1000000)⟩, ⟨249, true, (371477/500000)⟩, ⟨247, false, (173729/500000)⟩, ⟨124, true, (122981/250000)⟩, ⟨245, true, (223139/500000)⟩, ⟨239, true, (382359/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 38, [28, 69, 67], ⟨345, true, (42827/125000)⟩⟩, ⟨.polynomial 39, [29, 20, 63], ⟨349, true, (464589/1000000)⟩⟩, ⟨.polynomial 40, [69, 66, 16], ⟨145, true, (160349/500000)⟩⟩, ⟨.polynomial 41, [67, 65, 28], ⟨149, true, (197869/500000)⟩⟩, ⟨.polynomial 84, [0, 43], ⟨169, true, (167861/1000000)⟩⟩, ⟨.polynomial 70, [47, 51], ⟨146, true, (3316/15625)⟩⟩, ⟨.polynomial 85, [47, 51], ⟨167, true, (152523/1000000)⟩⟩, ⟨.polynomial 71, [44, 11], ⟨234, true, (16559/125000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (16559/125000)⟩, ⟨167, true, (152523/1000000)⟩, ⟨146, true, (3316/15625)⟩, ⟨169, true, (167861/1000000)⟩, ⟨149, true, (197869/500000)⟩, ⟨145, true, (160349/500000)⟩, ⟨349, true, (464589/1000000)⟩, ⟨345, true, (42827/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [5], ⟨134, false, (339651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 22, 32, 88, 43, 80, 75], ⟨468, true, (3873/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 78, 50, 89, 19, 41, 25], ⟨689, true, (36097/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 0, 33, 87, 93, 86, 18], ⟨236, true, (61851/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [65, 80, 38, 0, 18, 11, 9], ⟨456, true, (21343/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 81, 39, 1, 16, 11, 9], ⟨469, true, (454387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 82, 40, 2, 47, 33, 39], ⟨679, true, (48473/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 35, 88, 3, 96, 50, 92], ⟨16, true, (14901/125000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (14901/125000)⟩, ⟨679, true, (48473/200000)⟩, ⟨469, true, (454387/1000000)⟩, ⟨456, true, (21343/62500)⟩, ⟨236, true, (61851/500000)⟩, ⟨689, true, (36097/200000)⟩, ⟨468, true, (3873/25000)⟩, ⟨134, false, (339651/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [67, 83, 28, 45, 91, 87, 46], ⟨378, true, (19781/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [66, 3, 90, 49, 66], ⟨246, false, (82277/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [67, 4, 91, 50, 18, 83], ⟨569, true, (215819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [68, 81, 52, 48, 30, 75], ⟨47, false, (58583/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [69, 82, 53, 49, 44, 16], ⟨179, true, (212963/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [57, 6, 94, 59, 50, 24], ⟨246, true, (190721/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [58, 7, 95, 60, 14, 50, 20], ⟨346, true, (205513/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [59, 8, 96, 61, 98, 6, 54], ⟨368, true, (99023/1000000)⟩⟩]
def state44 : List Endpoint := [⟨368, true, (99023/1000000)⟩, ⟨346, true, (205513/1000000)⟩, ⟨246, true, (190721/1000000)⟩, ⟨179, true, (212963/1000000)⟩, ⟨47, false, (58583/200000)⟩, ⟨569, true, (215819/1000000)⟩, ⟨246, false, (82277/250000)⟩, ⟨378, true, (19781/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [60, 9, 97, 62, 74, 88, 20], ⟨146, false, (446831/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [61, 10, 98, 63, 74, 27], ⟨469, false, (583553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [74, 93, 95, 54, 14, 4, 100], ⟨267, true, (114229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [75, 94, 96, 55, 34, 30, 27], ⟨279, true, (11153/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [74, 7, 90, 92, 20, 36, 35], ⟨237, true, (51791/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [75, 8, 91, 93, 34, 32], ⟨247, true, (108157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [76, 9, 92, 94, 79, 54], ⟨279, false, (108571/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [77, 10, 93, 95, 103, 29], ⟨347, true, (31601/200000)⟩⟩]
def state45 : List Endpoint := [⟨347, true, (31601/200000)⟩, ⟨279, false, (108571/200000)⟩, ⟨247, true, (108157/500000)⟩, ⟨237, true, (51791/250000)⟩, ⟨279, true, (11153/25000)⟩, ⟨267, true, (114229/1000000)⟩, ⟨469, false, (583553/1000000)⟩, ⟨146, false, (446831/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨347, true, (31601/200000)⟩, ⟨279, false, (108571/200000)⟩, ⟨247, true, (108157/500000)⟩, ⟨237, true, (51791/250000)⟩, ⟨279, true, (11153/25000)⟩, ⟨267, true, (114229/1000000)⟩, ⟨469, false, (583553/1000000)⟩, ⟨146, false, (446831/1000000)⟩, ⟨368, true, (99023/1000000)⟩, ⟨346, true, (205513/1000000)⟩, ⟨246, true, (190721/1000000)⟩, ⟨179, true, (212963/1000000)⟩, ⟨47, false, (58583/200000)⟩, ⟨569, true, (215819/1000000)⟩, ⟨246, false, (82277/250000)⟩, ⟨16, true, (14901/125000)⟩, ⟨679, true, (48473/200000)⟩, ⟨469, true, (454387/1000000)⟩, ⟨456, true, (21343/62500)⟩, ⟨236, true, (61851/500000)⟩, ⟨689, true, (36097/200000)⟩, ⟨468, true, (3873/25000)⟩, ⟨134, false, (339651/500000)⟩, ⟨234, true, (16559/125000)⟩, ⟨167, true, (152523/1000000)⟩, ⟨146, true, (3316/15625)⟩, ⟨169, true, (167861/1000000)⟩, ⟨145, true, (160349/500000)⟩, ⟨125, true, (184747/500000)⟩, ⟨39, true, (212463/500000)⟩, ⟨257, true, (139361/1000000)⟩, ⟨139, true, (264513/1000000)⟩, ⟨29, true, (160237/1000000)⟩, ⟨379, true, (214973/1000000)⟩, ⟨369, true, (166583/1000000)⟩, ⟨69, true, (165343/1000000)⟩, ⟨126, true, (18641/200000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 33, 42, 44, 48, 50, 51, 52, 54, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [72, 15, 61], ⟨13, true, (38151/125000)⟩⟩, ⟨.polynomial 49, [72, 70, 22], ⟨48, true, (8523/25000)⟩⟩, ⟨.polynomial 72, [17, 71, 55], ⟨18, true, (38151/125000)⟩⟩, ⟨.polynomial 73, [72, 38, 23], ⟨89, true, (109707/250000)⟩⟩, ⟨.polynomial 51, [23, 70, 38], ⟨239, true, (76657/200000)⟩⟩, ⟨.polynomial 0, [7, 35, 65], ⟨245, true, (17947/40000)⟩⟩, ⟨.polynomial 86, [16, 42, 31], ⟨124, true, (9923/20000)⟩⟩, ⟨.polynomial 65, [9, 11, 62], ⟨249, true, (377717/500000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (377717/500000)⟩, ⟨124, true, (9923/20000)⟩, ⟨245, true, (17947/40000)⟩, ⟨239, true, (76657/200000)⟩, ⟨89, true, (109707/250000)⟩, ⟨18, true, (38151/125000)⟩, ⟨48, true, (8523/25000)⟩, ⟨13, true, (38151/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [50, 12, 63], ⟨247, false, (2699/8000)⟩⟩, ⟨.polynomial 53, [76, 75, 22], ⟨259, true, (401819/1000000)⟩⟩, ⟨.polynomial 74, [46, 15, 34], ⟨127, true, (359957/1000000)⟩⟩, ⟨.polynomial 75, [16, 77, 27], ⟨279, true, (224797/500000)⟩⟩, ⟨.polynomial 75, [13, 17, 78], ⟨679, false, (167813/500000)⟩⟩, ⟨.polynomial 54, [13, 75, 73], ⟨345, true, (68801/200000)⟩⟩, ⟨.polynomial 55, [14, 47, 69], ⟨349, true, (232989/500000)⟩⟩, ⟨.polynomial 1, [72, 70, 26], ⟨149, true, (398963/1000000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (398963/1000000)⟩, ⟨349, true, (232989/500000)⟩, ⟨345, true, (68801/200000)⟩, ⟨679, false, (167813/500000)⟩, ⟨279, true, (224797/500000)⟩, ⟨127, true, (359957/1000000)⟩, ⟨259, true, (401819/1000000)⟩, ⟨247, false, (2699/8000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [18, 82, 8, 21, 17], ⟨246, true, (98009/500000)⟩⟩, ⟨.polynomial 58, [85, 2, 12, 81, 64], ⟨389, true, (11967/100000)⟩⟩, ⟨.polynomial 7, [11, 73, 10, 75, 57], ⟨247, true, (5481/25000)⟩⟩, ⟨.polynomial 8, [84, 74, 4, 76, 58], ⟨347, true, (19781/125000)⟩⟩, ⟨.polynomial 59, [87, 37, 86, 38, 34], ⟨569, true, (224899/1000000)⟩⟩, ⟨.polynomial 87, [26, 47, 87, 45, 8], ⟨126, true, (49697/500000)⟩⟩, ⟨.polynomial 14, [11, 77, 10, 79, 13], ⟨179, true, (111579/500000)⟩⟩, ⟨.polynomial 14, [14, 61, 11, 80, 12], ⟨479, false, (103557/500000)⟩⟩]
def state48 : List Endpoint := [⟨479, false, (103557/500000)⟩, ⟨179, true, (111579/500000)⟩, ⟨126, true, (49697/500000)⟩, ⟨569, true, (224899/1000000)⟩, ⟨347, true, (19781/125000)⟩, ⟨247, true, (5481/25000)⟩, ⟨389, true, (11967/100000)⟩, ⟨246, true, (98009/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 15, [56, 8, 94, 16, 73], ⟨129, true, (15987/100000)⟩⟩, ⟨.polynomial 17, [11, 40, 52, 97, 88, 96, 47], ⟨56, true, (82079/500000)⟩⟩, ⟨.polynomial 67, [10, 98, 57, 97, 11, 41, 48], ⟨69, true, (34521/200000)⟩⟩, ⟨.polynomial 26, [11, 46, 2, 36, 19, 88, 70], ⟨369, true, (86973/500000)⟩⟩, ⟨.polynomial 27, [86, 31, 18, 8, 20, 90, 72], ⟨379, true, (27737/125000)⟩⟩, ⟨.polynomial 77, [103, 46, 4, 100, 99, 12, 36], ⟨29, true, (42161/250000)⟩⟩, ⟨.polynomial 78, [29, 47, 61, 101, 100, 39, 80], ⟨146, true, (21731/100000)⟩⟩, ⟨.polynomial 79, [30, 86, 101, 11, 60, 88, 43], ⟨139, true, (282059/1000000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (282059/1000000)⟩, ⟨146, true, (21731/100000)⟩, ⟨29, true, (42161/250000)⟩, ⟨379, true, (27737/125000)⟩, ⟨369, true, (86973/500000)⟩, ⟨69, true, (34521/200000)⟩, ⟨56, true, (82079/500000)⟩, ⟨129, true, (15987/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 80, [29, 87, 28, 89, 102, 88, 44], ⟨189, true, (265757/1000000)⟩⟩, ⟨.polynomial 81, [61, 88, 22, 91, 63, 17, 75], ⟨157, true, (4401/31250)⟩⟩, ⟨.polynomial 62, [57, 13, 19, 101, 29, 52, 76], ⟨356, true, (232763/1000000)⟩⟩, ⟨.polynomial 29, [58, 89, 27, 97, 30, 95, 75], ⟨257, true, (143067/1000000)⟩⟩, ⟨.polynomial 89, [30, 62, 94, 14, 26, 5, 78], ⟨156, true, (196097/1000000)⟩⟩, ⟨.polynomial 63, [21, 45, 5, 58, 22, 90, 59], ⟨689, true, (93139/500000)⟩⟩, ⟨.polynomial 68, [111, 109, 21], ⟨24, true, (191009/500000)⟩⟩, ⟨.polynomial 69, [111, 12, 11], ⟨39, true, (439551/1000000)⟩⟩]
def state50 : List Endpoint := [⟨39, true, (439551/1000000)⟩, ⟨24, true, (191009/500000)⟩, ⟨689, true, (93139/500000)⟩, ⟨156, true, (196097/1000000)⟩, ⟨257, true, (143067/1000000)⟩, ⟨356, true, (232763/1000000)⟩, ⟨157, true, (4401/31250)⟩, ⟨189, true, (265757/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨39, true, (439551/1000000)⟩, ⟨24, true, (191009/500000)⟩, ⟨689, true, (93139/500000)⟩, ⟨156, true, (196097/1000000)⟩, ⟨257, true, (143067/1000000)⟩, ⟨356, true, (232763/1000000)⟩, ⟨157, true, (4401/31250)⟩, ⟨189, true, (265757/1000000)⟩, ⟨139, true, (282059/1000000)⟩, ⟨146, true, (21731/100000)⟩, ⟨29, true, (42161/250000)⟩, ⟨379, true, (27737/125000)⟩, ⟨369, true, (86973/500000)⟩, ⟨69, true, (34521/200000)⟩, ⟨56, true, (82079/500000)⟩, ⟨129, true, (15987/100000)⟩, ⟨479, false, (103557/500000)⟩, ⟨179, true, (111579/500000)⟩, ⟨126, true, (49697/500000)⟩, ⟨569, true, (224899/1000000)⟩, ⟨347, true, (19781/125000)⟩, ⟨247, true, (5481/25000)⟩, ⟨389, true, (11967/100000)⟩, ⟨246, true, (98009/500000)⟩, ⟨279, true, (224797/500000)⟩, ⟨48, true, (8523/25000)⟩, ⟨13, true, (38151/125000)⟩, ⟨279, false, (108571/200000)⟩, ⟨237, true, (51791/250000)⟩, ⟨267, true, (114229/1000000)⟩, ⟨469, false, (583553/1000000)⟩, ⟨16, true, (14901/125000)⟩, ⟨679, true, (48473/200000)⟩, ⟨236, true, (61851/500000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 38, 39, 41, 43, 45, 46, 55, 56, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [64, 13, 2], ⟨89, true, (451883/1000000)⟩⟩, ⟨.polynomial 88, [34, 19, 57], ⟨123, true, (4939/15625)⟩⟩, ⟨.polynomial 33, [35, 63, 14], ⟨239, true, (48831/125000)⟩⟩, ⟨.polynomial 34, [24, 7, 58], ⟨245, true, (455307/1000000)⟩⟩, ⟨.polynomial 82, [27, 22, 13], ⟨124, true, (256361/500000)⟩⟩, ⟨.polynomial 35, [44, 29, 56], ⟨247, false, (333901/1000000)⟩⟩, ⟨.polynomial 35, [27, 30, 57], ⟨249, true, (380917/500000)⟩⟩, ⟨.polynomial 83, [69, 25, 10], ⟨125, true, (388491/1000000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (388491/1000000)⟩, ⟨249, true, (380917/500000)⟩, ⟨247, false, (333901/1000000)⟩, ⟨124, true, (256361/500000)⟩, ⟨245, true, (455307/1000000)⟩, ⟨239, true, (48831/125000)⟩, ⟨123, true, (4939/15625)⟩, ⟨89, true, (451883/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [70, 69, 27], ⟨259, true, (410899/1000000)⟩⟩, ⟨.polynomial 38, [29, 66, 64], ⟨345, true, (43031/125000)⟩⟩, ⟨.polynomial 39, [30, 21, 61], ⟨349, true, (59143/125000)⟩⟩, ⟨.polynomial 40, [66, 63, 17], ⟨145, true, (20427/62500)⟩⟩, ⟨.polynomial 41, [64, 63, 29], ⟨149, true, (204579/500000)⟩⟩, ⟨.polynomial 84, [0, 43], ⟨169, true, (2197/12500)⟩⟩, ⟨.polynomial 85, [46, 49], ⟨167, true, (3213/20000)⟩⟩, ⟨.polynomial 71, [43, 9], ⟨234, true, (69773/500000)⟩⟩]
def state52 : List Endpoint := [⟨234, true, (69773/500000)⟩, ⟨167, true, (3213/20000)⟩, ⟨169, true, (2197/12500)⟩, ⟨149, true, (204579/500000)⟩, ⟨145, true, (20427/62500)⟩, ⟨349, true, (59143/125000)⟩, ⟨345, true, (43031/125000)⟩, ⟨259, true, (410899/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [4], ⟨134, false, (42073/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 22, 31, 84, 42, 76, 71], ⟨468, true, (158837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 74, 49, 85, 17, 40, 25], ⟨689, true, (187067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 0, 32, 83, 89, 82, 16], ⟨236, true, (124581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [63, 76, 38, 0, 16, 10, 8], ⟨456, true, (173779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 77, 39, 1, 14, 10, 8], ⟨469, true, (46849/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 78, 40, 2, 46, 33, 39], ⟨679, true, (254219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 35, 84, 3, 92, 49, 88], ⟨16, true, (119209/1000000)⟩⟩]
def state53 : List Endpoint := [⟨16, true, (119209/1000000)⟩, ⟨679, true, (254219/1000000)⟩, ⟨469, true, (46849/100000)⟩, ⟨456, true, (173779/500000)⟩, ⟨236, true, (124581/1000000)⟩, ⟨689, true, (187067/1000000)⟩, ⟨468, true, (158837/1000000)⟩, ⟨134, false, (42073/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [63, 2, 85, 47, 63], ⟨246, false, (63001/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [64, 3, 86, 48, 16, 78], ⟨569, true, (45899/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [65, 77, 50, 47, 27, 72], ⟨47, false, (279209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 78, 51, 48, 90, 86, 49], ⟨378, true, (99671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [67, 79, 52, 49, 43, 15], ⟨179, true, (113419/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [56, 6, 90, 58, 50, 22], ⟨246, true, (98933/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [57, 7, 91, 59, 14, 50, 19], ⟨346, true, (106473/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [58, 8, 92, 60, 94, 3, 53], ⟨368, true, (49877/500000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (49877/500000)⟩, ⟨346, true, (106473/500000)⟩, ⟨246, true, (98933/500000)⟩, ⟨179, true, (113419/500000)⟩, ⟨378, true, (99671/1000000)⟩, ⟨47, false, (279209/1000000)⟩, ⟨569, true, (45899/200000)⟩, ⟨246, false, (63001/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [59, 9, 93, 61, 72, 84, 19], ⟨146, false, (219937/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [60, 10, 94, 62, 72, 49], ⟨469, false, (72173/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [72, 89, 91, 54, 14, 4, 96], ⟨267, true, (23111/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [73, 90, 92, 55, 32, 28, 26], ⟨279, true, (57213/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [72, 7, 87, 88, 20, 34, 33], ⟨237, true, (107229/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [73, 8, 88, 89, 32, 30], ⟨247, true, (6977/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [74, 9, 89, 90, 77, 53], ⟨279, false, (270709/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [75, 10, 90, 91, 99, 28], ⟨347, true, (159503/1000000)⟩⟩]
def state55 : List Endpoint := [⟨347, true, (159503/1000000)⟩, ⟨279, false, (270709/500000)⟩, ⟨247, true, (6977/31250)⟩, ⟨237, true, (107229/500000)⟩, ⟨279, true, (57213/125000)⟩, ⟨267, true, (23111/200000)⟩, ⟨469, false, (72173/125000)⟩, ⟨146, false, (219937/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨347, true, (159503/1000000)⟩, ⟨279, false, (270709/500000)⟩, ⟨247, true, (6977/31250)⟩, ⟨237, true, (107229/500000)⟩, ⟨279, true, (57213/125000)⟩, ⟨267, true, (23111/200000)⟩, ⟨469, false, (72173/125000)⟩, ⟨146, false, (219937/500000)⟩, ⟨368, true, (49877/500000)⟩, ⟨346, true, (106473/500000)⟩, ⟨179, true, (113419/500000)⟩, ⟨47, false, (279209/1000000)⟩, ⟨569, true, (45899/200000)⟩, ⟨246, false, (63001/200000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨679, true, (254219/1000000)⟩, ⟨469, true, (46849/100000)⟩, ⟨456, true, (173779/500000)⟩, ⟨236, true, (124581/1000000)⟩, ⟨468, true, (158837/1000000)⟩, ⟨134, false, (42073/62500)⟩, ⟨234, true, (69773/500000)⟩, ⟨167, true, (3213/20000)⟩, ⟨169, true, (2197/12500)⟩, ⟨145, true, (20427/62500)⟩, ⟨125, true, (388491/1000000)⟩, ⟨39, true, (439551/1000000)⟩, ⟨257, true, (143067/1000000)⟩, ⟨139, true, (282059/1000000)⟩, ⟨29, true, (42161/250000)⟩, ⟨379, true, (27737/125000)⟩, ⟨369, true, (86973/500000)⟩, ⟨126, true, (49697/500000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 32, 40, 44, 48, 50, 51, 52, 58, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [64, 14, 53], ⟨13, true, (305209/1000000)⟩⟩, ⟨.polynomial 49, [64, 62, 20], ⟨48, true, (344837/1000000)⟩⟩, ⟨.polynomial 51, [20, 60, 33], ⟨239, true, (391527/1000000)⟩⟩, ⟨.polynomial 65, [5, 7, 51], ⟨249, true, (48373/62500)⟩⟩, ⟨.polynomial 65, [42, 8, 52], ⟨247, false, (325791/1000000)⟩⟩, ⟨.polynomial 53, [64, 63, 17], ⟨259, true, (83099/200000)⟩⟩, ⟨.polynomial 74, [38, 11, 28], ⟨127, true, (375599/1000000)⟩⟩, ⟨.polynomial 75, [12, 65, 22], ⟨279, true, (231387/500000)⟩⟩]
def state56 : List Endpoint := [⟨279, true, (231387/500000)⟩, ⟨127, true, (375599/1000000)⟩, ⟨259, true, (83099/200000)⟩, ⟨247, false, (325791/1000000)⟩, ⟨249, true, (48373/62500)⟩, ⟨239, true, (391527/1000000)⟩, ⟨48, true, (344837/1000000)⟩, ⟨13, true, (305209/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 75, [9, 13, 66], ⟨679, false, (332863/1000000)⟩⟩, ⟨.polynomial 54, [9, 63, 61], ⟨345, true, (345503/1000000)⟩⟩, ⟨.polynomial 55, [10, 40, 58], ⟨349, true, (474399/1000000)⟩⟩, ⟨.polynomial 1, [60, 59, 21], ⟨149, true, (206419/500000)⟩⟩, ⟨.polynomial 57, [14, 70, 8, 17, 13], ⟨246, true, (101769/500000)⟩⟩, ⟨.polynomial 58, [73, 2, 10, 69, 55], ⟨389, true, (61009/500000)⟩⟩, ⟨.polynomial 8, [71, 62, 3, 63, 49], ⟨347, true, (159723/1000000)⟩⟩, ⟨.polynomial 59, [74, 31, 73, 32, 28], ⟨569, true, (60231/250000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (60231/250000)⟩, ⟨347, true, (159723/1000000)⟩, ⟨389, true, (61009/500000)⟩, ⟨246, true, (101769/500000)⟩, ⟨149, true, (206419/500000)⟩, ⟨349, true, (474399/1000000)⟩, ⟨345, true, (345503/1000000)⟩, ⟨679, false, (332863/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 87, [21, 39, 74, 38, 7], ⟨126, true, (1059/10000)⟩⟩, ⟨.polynomial 90, [26, 40, 70, 33, 24], ⟨369, true, (23017/125000)⟩⟩, ⟨.polynomial 14, [11, 66, 10, 67, 52], ⟨247, true, (113027/500000)⟩⟩, ⟨.polynomial 14, [12, 67, 11, 68, 14], ⟨179, true, (239321/1000000)⟩⟩, ⟨.polynomial 14, [15, 54, 12, 69, 13], ⟨479, false, (46147/250000)⟩⟩, ⟨.polynomial 15, [50, 9, 83, 17, 65], ⟨129, true, (42177/250000)⟩⟩, ⟨.polynomial 91, [16, 70, 14, 72, 60], ⟨579, true, (23297/250000)⟩⟩, ⟨.polynomial 17, [13, 37, 47, 87, 78, 86, 43], ⟨56, true, (166767/1000000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (166767/1000000)⟩, ⟨579, true, (23297/250000)⟩, ⟨129, true, (42177/250000)⟩, ⟨479, false, (46147/250000)⟩, ⟨179, true, (239321/1000000)⟩, ⟨247, true, (113027/500000)⟩, ⟨369, true, (23017/125000)⟩, ⟨126, true, (1059/10000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [12, 88, 52, 87, 13, 38, 44], ⟨69, true, (180011/1000000)⟩⟩, ⟨.polynomial 27, [75, 28, 19, 10, 21, 79, 65], ⟨379, true, (114701/500000)⟩⟩, ⟨.polynomial 77, [92, 42, 4, 89, 88, 13, 33], ⟨29, true, (177751/1000000)⟩⟩, ⟨.polynomial 78, [26, 43, 55, 90, 89, 36, 72], ⟨146, true, (112603/500000)⟩⟩, ⟨.polynomial 79, [27, 76, 90, 13, 54, 77, 39], ⟨139, true, (75317/250000)⟩⟩, ⟨.polynomial 81, [54, 77, 22, 79, 56, 17, 67], ⟨157, true, (148459/1000000)⟩⟩, ⟨.polynomial 62, [51, 14, 19, 89, 27, 47, 68], ⟨356, true, (121973/500000)⟩⟩, ⟨.polynomial 29, [52, 8, 27, 85, 28, 83, 67], ⟨257, true, (36727/250000)⟩⟩]
def state59 : List Endpoint := [⟨257, true, (36727/250000)⟩, ⟨356, true, (121973/500000)⟩, ⟨157, true, (148459/1000000)⟩, ⟨139, true, (75317/250000)⟩, ⟨146, true, (112603/500000)⟩, ⟨29, true, (177751/1000000)⟩, ⟨379, true, (114701/500000)⟩, ⟨69, true, (180011/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨257, true, (36727/250000)⟩, ⟨356, true, (121973/500000)⟩, ⟨157, true, (148459/1000000)⟩, ⟨139, true, (75317/250000)⟩, ⟨146, true, (112603/500000)⟩, ⟨29, true, (177751/1000000)⟩, ⟨379, true, (114701/500000)⟩, ⟨69, true, (180011/1000000)⟩, ⟨56, true, (166767/1000000)⟩, ⟨129, true, (42177/250000)⟩, ⟨479, false, (46147/250000)⟩, ⟨179, true, (239321/1000000)⟩, ⟨247, true, (113027/500000)⟩, ⟨369, true, (23017/125000)⟩, ⟨126, true, (1059/10000)⟩, ⟨569, true, (60231/250000)⟩, ⟨347, true, (159723/1000000)⟩, ⟨389, true, (61009/500000)⟩, ⟨246, true, (101769/500000)⟩, ⟨149, true, (206419/500000)⟩, ⟨349, true, (474399/1000000)⟩, ⟨279, true, (231387/500000)⟩, ⟨48, true, (344837/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨279, false, (270709/500000)⟩, ⟨237, true, (107229/500000)⟩, ⟨267, true, (23111/200000)⟩, ⟨469, false, (72173/125000)⟩, ⟨368, true, (49877/500000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨679, true, (254219/1000000)⟩, ⟨469, true, (46849/100000)⟩, ⟨236, true, (124581/1000000)⟩, ⟨468, true, (158837/1000000)⟩, ⟨134, false, (42073/62500)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 30, 31, 33, 35, 37, 38, 40, 46, 47, 48, 50, 51, 52, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [19, 28, 3, 33, 20, 47, 34], ⟨689, true, (197801/1000000)⟩⟩, ⟨.polynomial 68, [65, 63, 19], ⟨24, true, (194769/500000)⟩⟩, ⟨.polynomial 69, [65, 9, 15], ⟨39, true, (457147/1000000)⟩⟩, ⟨.polynomial 88, [35, 17, 56], ⟨123, true, (323481/1000000)⟩⟩, ⟨.polynomial 33, [36, 61, 17], ⟨239, true, (401717/1000000)⟩⟩, ⟨.polynomial 34, [17, 5, 57], ⟨245, true, (232981/500000)⟩⟩, ⟨.polynomial 82, [24, 20, 10], ⟨124, true, (133661/250000)⟩⟩, ⟨.polynomial 35, [46, 28, 55], ⟨247, false, (320721/1000000)⟩⟩]
def state60 : List Endpoint := [⟨247, false, (320721/1000000)⟩, ⟨124, true, (133661/250000)⟩, ⟨245, true, (232981/500000)⟩, ⟨239, true, (401717/1000000)⟩, ⟨123, true, (323481/1000000)⟩, ⟨39, true, (457147/1000000)⟩, ⟨24, true, (194769/500000)⟩, ⟨689, true, (197801/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 35, [20, 29, 56], ⟨249, true, (195457/250000)⟩⟩, ⟨.polynomial 36, [67, 66, 24], ⟨259, true, (106731/250000)⟩⟩, ⟨.polynomial 38, [26, 64, 62], ⟨345, true, (345723/1000000)⟩⟩, ⟨.polynomial 39, [27, 17, 59], ⟨349, true, (3857/8000)⟩⟩, ⟨.polynomial 40, [64, 61, 14], ⟨145, true, (334459/1000000)⟩⟩, ⟨.polynomial 41, [62, 61, 24], ⟨149, true, (425321/1000000)⟩⟩, ⟨.polynomial 84, [0, 41], ⟨169, true, (46317/250000)⟩⟩, ⟨.polynomial 70, [46, 52], ⟨146, true, (45071/200000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (45071/200000)⟩, ⟨169, true, (46317/250000)⟩, ⟨149, true, (425321/1000000)⟩, ⟨145, true, (334459/1000000)⟩, ⟨349, true, (3857/8000)⟩, ⟨345, true, (345723/1000000)⟩, ⟨259, true, (106731/250000)⟩, ⟨249, true, (195457/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 85, [46, 52], ⟨167, true, (168507/1000000)⟩⟩, ⟨.polynomial 71, [42, 9], ⟨234, true, (147223/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨134, false, (665541/1000000)⟩⟩, ⟨.polynomial 92, [8], ⟨135, false, (654277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 21, 28, 83, 42, 75, 71], ⟨468, true, (163091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 20, 28, 81, 87, 80, 16], ⟨236, true, (31439/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [64, 75, 36, 0, 16, 11, 9], ⟨456, true, (88699/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 76, 37, 1, 14, 11, 9], ⟨469, true, (484671/1000000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (484671/1000000)⟩, ⟨456, true, (88699/250000)⟩, ⟨236, true, (31439/250000)⟩, ⟨468, true, (163091/1000000)⟩, ⟨135, false, (654277/1000000)⟩, ⟨134, false, (665541/1000000)⟩, ⟨234, true, (147223/1000000)⟩, ⟨167, true, (168507/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 77, 38, 2, 45, 30, 35], ⟨679, true, (16511/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [66, 77, 25, 37, 21, 6, 5], ⟨137, false, (132137/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [65, 2, 83, 44, 65], ⟨246, false, (37353/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [66, 3, 84, 45, 17, 77], ⟨569, true, (245941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [67, 76, 49, 40, 26, 72], ⟨47, false, (26579/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 77, 50, 41, 88, 84, 46], ⟨378, true, (100483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [69, 78, 51, 42, 39, 16], ⟨179, true, (121231/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [55, 6, 88, 57, 43, 22], ⟨246, true, (41139/200000)⟩⟩]
def state63 : List Endpoint := [⟨246, true, (41139/200000)⟩, ⟨179, true, (121231/500000)⟩, ⟨378, true, (100483/1000000)⟩, ⟨47, false, (26579/100000)⟩, ⟨569, true, (245941/1000000)⟩, ⟨246, false, (37353/125000)⟩, ⟨137, false, (132137/250000)⟩, ⟨679, true, (16511/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [56, 7, 89, 58, 14, 48, 20], ⟨346, true, (13803/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [57, 8, 90, 59, 92, 3, 50], ⟨368, true, (50239/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [58, 9, 91, 60, 74, 83, 20], ⟨146, false, (432117/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [59, 10, 92, 61, 74, 45], ⟨469, false, (22823/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [74, 88, 90, 52, 14, 4, 94], ⟨267, true, (29261/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [75, 89, 91, 53, 32, 28, 27], ⟨279, true, (471709/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [75, 7, 86, 87, 100, 67, 45], ⟨67, true, (1763/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [76, 8, 87, 88, 21, 35, 34], ⟨237, true, (111339/500000)⟩⟩]
def state64 : List Endpoint := [⟨237, true, (111339/500000)⟩, ⟨67, true, (1763/15625)⟩, ⟨279, true, (471709/1000000)⟩, ⟨267, true, (29261/250000)⟩, ⟨469, false, (22823/40000)⟩, ⟨146, false, (432117/1000000)⟩, ⟨368, true, (50239/500000)⟩, ⟨346, true, (13803/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨237, true, (111339/500000)⟩, ⟨67, true, (1763/15625)⟩, ⟨279, true, (471709/1000000)⟩, ⟨267, true, (29261/250000)⟩, ⟨469, false, (22823/40000)⟩, ⟨146, false, (432117/1000000)⟩, ⟨368, true, (50239/500000)⟩, ⟨346, true, (13803/62500)⟩, ⟨246, true, (41139/200000)⟩, ⟨179, true, (121231/500000)⟩, ⟨47, false, (26579/100000)⟩, ⟨569, true, (245941/1000000)⟩, ⟨246, false, (37353/125000)⟩, ⟨137, false, (132137/250000)⟩, ⟨679, true, (16511/62500)⟩, ⟨469, true, (484671/1000000)⟩, ⟨456, true, (88699/250000)⟩, ⟨236, true, (31439/250000)⟩, ⟨468, true, (163091/1000000)⟩, ⟨134, false, (665541/1000000)⟩, ⟨234, true, (147223/1000000)⟩, ⟨167, true, (168507/1000000)⟩, ⟨146, true, (45071/200000)⟩, ⟨169, true, (46317/250000)⟩, ⟨145, true, (334459/1000000)⟩, ⟨349, true, (3857/8000)⟩, ⟨249, true, (195457/250000)⟩, ⟨124, true, (133661/250000)⟩, ⟨39, true, (457147/1000000)⟩, ⟨257, true, (36727/250000)⟩, ⟨29, true, (177751/1000000)⟩, ⟨379, true, (114701/500000)⟩, ⟨69, true, (180011/1000000)⟩, ⟨129, true, (42177/250000)⟩, ⟨369, true, (23017/125000)⟩, ⟨126, true, (1059/10000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 31, 33, 37, 40, 45, 46, 47, 49, 53, 54, 63, 69, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [40, 9, 49, 50, 27, 26], ⟨247, true, (230607/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [41, 10, 50, 51, 42, 34], ⟨279, false, (53987/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [42, 11, 51, 52, 57, 27], ⟨347, true, (40269/250000)⟩⟩, ⟨.polynomial 51, [20, 59, 37], ⟨239, true, (100723/250000)⟩⟩, ⟨.polynomial 86, [12, 39, 26], ⟨124, true, (10739/20000)⟩⟩, ⟨.polynomial 65, [4, 7, 54], ⟨249, true, (198829/250000)⟩⟩, ⟨.polynomial 65, [47, 8, 55], ⟨247, false, (155893/500000)⟩⟩, ⟨.polynomial 53, [64, 63, 18], ⟨259, true, (431941/1000000)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (431941/1000000)⟩, ⟨247, false, (155893/500000)⟩, ⟨249, true, (198829/250000)⟩, ⟨124, true, (10739/20000)⟩, ⟨239, true, (100723/250000)⟩, ⟨347, true, (40269/250000)⟩, ⟨279, false, (53987/100000)⟩, ⟨247, true, (230607/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [43, 11, 29], ⟨127, true, (391451/1000000)⟩⟩, ⟨.polynomial 75, [12, 65, 23], ⟨279, true, (23711/50000)⟩⟩, ⟨.polynomial 75, [8, 13, 66], ⟨679, false, (164913/500000)⟩⟩, ⟨.polynomial 54, [8, 65, 63], ⟨345, true, (86769/250000)⟩⟩, ⟨.polynomial 55, [9, 43, 61], ⟨349, true, (241739/500000)⟩⟩, ⟨.polynomial 1, [63, 62, 22], ⟨149, true, (214231/500000)⟩⟩, ⟨.polynomial 57, [13, 70, 8, 17, 12], ⟨246, true, (212149/1000000)⟩⟩, ⟨.polynomial 8, [70, 64, 2, 65, 55], ⟨347, true, (161313/1000000)⟩⟩]
def state66 : List Endpoint := [⟨347, true, (161313/1000000)⟩, ⟨246, true, (212149/1000000)⟩, ⟨149, true, (214231/500000)⟩, ⟨349, true, (241739/500000)⟩, ⟨345, true, (86769/250000)⟩, ⟨679, false, (164913/500000)⟩, ⟨279, true, (23711/50000)⟩, ⟨127, true, (391451/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 93, [17, 72, 48, 19, 5], ⟨26, true, (47847/500000)⟩⟩, ⟨.polynomial 59, [74, 32, 73, 33, 29], ⟨569, true, (130629/500000)⟩⟩, ⟨.polynomial 87, [21, 41, 74, 39, 7], ⟨126, true, (56629/500000)⟩⟩, ⟨.polynomial 90, [26, 42, 72, 34, 24], ⟨369, true, (99499/500000)⟩⟩, ⟨.polynomial 94, [49, 70, 11, 72, 13], ⟨157, true, (80291/500000)⟩⟩, ⟨.polynomial 14, [12, 70, 11, 71, 60], ⟨247, true, (46683/200000)⟩⟩, ⟨.polynomial 14, [13, 71, 12, 72, 15], ⟨179, true, (258213/1000000)⟩⟩, ⟨.polynomial 14, [16, 62, 13, 73, 14], ⟨479, false, (81027/500000)⟩⟩]
def state67 : List Endpoint := [⟨479, false, (81027/500000)⟩, ⟨179, true, (258213/1000000)⟩, ⟨247, true, (46683/200000)⟩, ⟨157, true, (80291/500000)⟩, ⟨369, true, (99499/500000)⟩, ⟨126, true, (56629/500000)⟩, ⟨569, true, (130629/500000)⟩, ⟨26, true, (47847/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 15, [54, 10, 84, 18, 70], ⟨129, true, (178861/1000000)⟩⟩, ⟨.polynomial 95, [12, 48, 5, 11, 29], ⟨139, true, (15321/50000)⟩⟩, ⟨.polynomial 67, [12, 88, 0, 87, 13, 63, 45], ⟨69, true, (23661/125000)⟩⟩, ⟨.polynomial 96, [15, 2, 51, 23, 82, 19, 68], ⟨135, true, (3521/8000)⟩⟩, ⟨.polynomial 97, [83, 18, 78, 24, 12, 3, 69], ⟨137, true, (39041/125000)⟩⟩, ⟨.polynomial 98, [32, 3, 19, 82, 85, 0, 18], ⟨123, true, (165259/500000)⟩⟩, ⟨.polynomial 27, [81, 30, 22, 14, 24, 84, 73], ⟨379, true, (23819/100000)⟩⟩, ⟨.polynomial 77, [94, 46, 6, 92, 91, 16, 36], ⟨29, true, (188463/1000000)⟩⟩]
def state68 : List Endpoint := [⟨29, true, (188463/1000000)⟩, ⟨379, true, (23819/100000)⟩, ⟨123, true, (165259/500000)⟩, ⟨137, true, (39041/125000)⟩, ⟨135, true, (3521/8000)⟩, ⟨69, true, (23661/125000)⟩, ⟨139, true, (15321/50000)⟩, ⟨129, true, (178861/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨29, true, (188463/1000000)⟩, ⟨379, true, (23819/100000)⟩, ⟨123, true, (165259/500000)⟩, ⟨135, true, (3521/8000)⟩, ⟨69, true, (23661/125000)⟩, ⟨139, true, (15321/50000)⟩, ⟨479, false, (81027/500000)⟩, ⟨179, true, (258213/1000000)⟩, ⟨247, true, (46683/200000)⟩, ⟨157, true, (80291/500000)⟩, ⟨369, true, (99499/500000)⟩, ⟨126, true, (56629/500000)⟩, ⟨569, true, (130629/500000)⟩, ⟨26, true, (47847/500000)⟩, ⟨347, true, (161313/1000000)⟩, ⟨246, true, (212149/1000000)⟩, ⟨149, true, (214231/500000)⟩, ⟨349, true, (241739/500000)⟩, ⟨279, true, (23711/50000)⟩, ⟨124, true, (10739/20000)⟩, ⟨279, false, (53987/100000)⟩, ⟨237, true, (111339/500000)⟩, ⟨267, true, (29261/250000)⟩, ⟨469, false, (22823/40000)⟩, ⟨368, true, (50239/500000)⟩, ⟨346, true, (13803/62500)⟩, ⟨47, false, (26579/100000)⟩, ⟨137, false, (132137/250000)⟩, ⟨679, true, (16511/62500)⟩, ⟨469, true, (484671/1000000)⟩, ⟨236, true, (31439/250000)⟩, ⟨468, true, (163091/1000000)⟩, ⟨134, false, (665541/1000000)⟩, ⟨234, true, (147223/1000000)⟩, ⟨39, true, (457147/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 27, 30, 32, 35, 36, 38, 39, 42, 45, 46, 47, 49, 50, 51, 52, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 78, [35, 29, 5, 60, 59, 25, 46], ⟨146, true, (46933/200000)⟩⟩, ⟨.polynomial 99, [63, 49, 60, 9, 1, 50, 27], ⟨129, true, (36031/200000)⟩⟩, ⟨.polynomial 79, [37, 50, 61, 16, 36, 51, 28], ⟨139, true, (40399/125000)⟩⟩, ⟨.polynomial 100, [36, 12, 22, 56, 5, 54, 35], ⟨257, true, (78369/500000)⟩⟩, ⟨.polynomial 63, [20, 28, 1, 35, 21, 51, 36], ⟨689, true, (211443/1000000)⟩⟩, ⟨.polynomial 68, [18, 65, 20], ⟨24, true, (400843/1000000)⟩⟩, ⟨.polynomial 88, [36, 17, 58], ⟨123, true, (166007/500000)⟩⟩, ⟨.polynomial 33, [37, 62, 17], ⟨239, true, (208877/500000)⟩⟩]
def state69 : List Endpoint := [⟨239, true, (208877/500000)⟩, ⟨123, true, (166007/500000)⟩, ⟨24, true, (400843/1000000)⟩, ⟨689, true, (211443/1000000)⟩, ⟨257, true, (78369/500000)⟩, ⟨139, true, (40399/125000)⟩, ⟨129, true, (36031/200000)⟩, ⟨146, true, (46933/200000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 34, [16, 4, 59], ⟨245, true, (483153/1000000)⟩⟩, ⟨.polynomial 82, [24, 20, 8], ⟨124, true, (70009/125000)⟩⟩, ⟨.polynomial 35, [50, 28, 58], ⟨247, false, (12371/40000)⟩⟩, ⟨.polynomial 35, [19, 29, 59], ⟨249, true, (160127/200000)⟩⟩, ⟨.polynomial 36, [68, 67, 24], ⟨259, true, (223629/500000)⟩⟩, ⟨.polynomial 38, [27, 66, 64], ⟨345, true, (347313/1000000)⟩⟩, ⟨.polynomial 39, [28, 15, 62], ⟨349, true, (492503/1000000)⟩⟩, ⟨.polynomial 101, [42, 16, 53], ⟨139, false, (635269/1000000)⟩⟩]
def state70 : List Endpoint := [⟨139, false, (635269/1000000)⟩, ⟨349, true, (492503/1000000)⟩, ⟨345, true, (347313/1000000)⟩, ⟨259, true, (223629/500000)⟩, ⟨249, true, (160127/200000)⟩, ⟨247, false, (12371/40000)⟩, ⟨124, true, (70009/125000)⟩, ⟨245, true, (483153/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 40, [67, 65, 25], ⟨145, true, (173291/500000)⟩⟩, ⟨.polynomial 41, [66, 65, 24], ⟨149, true, (444213/1000000)⟩⟩, ⟨.polynomial 84, [0, 41], ⟨169, true, (98227/500000)⟩⟩, ⟨.polynomial 85, [47, 57], ⟨167, true, (175107/1000000)⟩⟩, ⟨.polynomial 71, [41, 9], ⟨234, true, (155357/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨134, false, (326709/500000)⟩⟩, ⟨.polynomial 92, [8], ⟨135, false, (652687/1000000)⟩⟩, ⟨.polynomial 92, [26], ⟨345, false, (4479/8000)⟩⟩]
def state71 : List Endpoint := [⟨345, false, (4479/8000)⟩, ⟨135, false, (652687/1000000)⟩, ⟨134, false, (326709/500000)⟩, ⟨234, true, (155357/1000000)⟩, ⟨167, true, (175107/1000000)⟩, ⟨169, true, (98227/500000)⟩, ⟨149, true, (444213/1000000)⟩, ⟨145, true, (173291/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 19, 28, 82, 87, 81, 16], ⟨236, true, (127457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 77, 36, 0, 16, 11, 8], ⟨456, true, (365951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 78, 37, 1, 14, 11, 8], ⟨469, true, (502723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 79, 38, 2, 45, 28, 34], ⟨679, true, (68829/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [70, 79, 24, 36, 21, 6, 5], ⟨137, false, (16261/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [69, 2, 84, 44, 69], ⟨246, false, (70193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [70, 3, 85, 45, 17, 80], ⟨569, true, (266397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [71, 79, 49, 39, 25, 76], ⟨47, false, (25363/100000)⟩⟩]
def state72 : List Endpoint := [⟨47, false, (25363/100000)⟩, ⟨569, true, (266397/1000000)⟩, ⟨246, false, (70193/250000)⟩, ⟨137, false, (16261/31250)⟩, ⟨679, true, (68829/250000)⟩, ⟨469, true, (502723/1000000)⟩, ⟨456, true, (365951/1000000)⟩, ⟨236, true, (127457/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨47, false, (25363/100000)⟩, ⟨569, true, (266397/1000000)⟩, ⟨246, false, (70193/250000)⟩, ⟨137, false, (16261/31250)⟩, ⟨679, true, (68829/250000)⟩, ⟨469, true, (502723/1000000)⟩, ⟨456, true, (365951/1000000)⟩, ⟨345, false, (4479/8000)⟩, ⟨134, false, (326709/500000)⟩, ⟨234, true, (155357/1000000)⟩, ⟨167, true, (175107/1000000)⟩, ⟨169, true, (98227/500000)⟩, ⟨149, true, (444213/1000000)⟩, ⟨145, true, (173291/500000)⟩, ⟨139, false, (635269/1000000)⟩, ⟨349, true, (492503/1000000)⟩, ⟨259, true, (223629/500000)⟩, ⟨249, true, (160127/200000)⟩, ⟨124, true, (70009/125000)⟩, ⟨239, true, (208877/500000)⟩, ⟨123, true, (166007/500000)⟩, ⟨257, true, (78369/500000)⟩, ⟨129, true, (36031/200000)⟩, ⟨146, true, (46933/200000)⟩, ⟨29, true, (188463/1000000)⟩, ⟨379, true, (23819/100000)⟩, ⟨69, true, (23661/125000)⟩, ⟨479, false, (81027/500000)⟩, ⟨247, true, (46683/200000)⟩, ⟨369, true, (99499/500000)⟩, ⟨126, true, (56629/500000)⟩, ⟨347, true, (161313/1000000)⟩, ⟨279, true, (23711/50000)⟩, ⟨279, false, (53987/100000)⟩, ⟨237, true, (111339/500000)⟩, ⟨267, true, (29261/250000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 28, 30, 31, 32, 33, 36, 38, 40, 42, 43, 46, 50, 52, 53, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [41, 47, 32, 28, 22, 12], ⟨179, true, (259453/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [34, 5, 55, 36, 35, 20], ⟨236, true, (4029/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [35, 6, 56, 37, 30, 19], ⟨246, true, (106893/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [36, 7, 57, 38, 12, 34, 18], ⟨346, true, (57369/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [37, 8, 58, 39, 46, 52, 16], ⟨146, false, (105789/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [38, 9, 59, 40, 46, 32], ⟨469, false, (281699/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [13, 56, 58, 37, 4, 3, 61], ⟨267, true, (119031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [14, 57, 59, 38, 26, 24, 23], ⟨279, true, (244927/500000)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (244927/500000)⟩, ⟨267, true, (119031/1000000)⟩, ⟨469, false, (281699/500000)⟩, ⟨146, false, (105789/250000)⟩, ⟨346, true, (57369/250000)⟩, ⟨246, true, (106893/500000)⟩, ⟨236, true, (4029/31250)⟩, ⟨179, true, (259453/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 7, 55, 56, 65, 45, 34], ⟨67, true, (114457/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [49, 8, 56, 57, 18, 29, 28], ⟨237, true, (116133/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [50, 9, 57, 58, 28, 27], ⟨247, true, (59589/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [51, 10, 58, 59, 52, 33], ⟨279, false, (67233/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [52, 11, 59, 60, 65, 27], ⟨347, true, (81447/500000)⟩⟩, ⟨.polynomial 51, [11, 67, 42], ⟨239, true, (210463/500000)⟩⟩, ⟨.polynomial 0, [3, 35, 64], ⟨245, true, (244047/500000)⟩⟩, ⟨.polynomial 86, [12, 45, 38], ⟨124, true, (561709/1000000)⟩⟩]
def state74 : List Endpoint := [⟨124, true, (561709/1000000)⟩, ⟨245, true, (244047/500000)⟩, ⟨239, true, (210463/500000)⟩, ⟨347, true, (81447/500000)⟩, ⟨279, false, (67233/125000)⟩, ⟨247, true, (59589/250000)⟩, ⟨237, true, (116133/500000)⟩, ⟨67, true, (114457/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 65, [5, 8, 63], ⟨249, true, (82121/100000)⟩⟩, ⟨.polynomial 65, [58, 9, 64], ⟨247, false, (293641/1000000)⟩⟩, ⟨.polynomial 53, [73, 72, 19], ⟨259, true, (452397/1000000)⟩⟩, ⟨.polynomial 74, [49, 12, 29], ⟨127, true, (101849/250000)⟩⟩, ⟨.polynomial 75, [8, 13, 74], ⟨679, false, (325833/1000000)⟩⟩, ⟨.polynomial 55, [8, 46, 68], ⟨349, true, (123521/250000)⟩⟩, ⟨.polynomial 1, [70, 69, 21], ⟨149, true, (445453/1000000)⟩⟩, ⟨.polynomial 102, [13, 77, 9, 16, 11], ⟨236, true, (2083/15625)⟩⟩]
def state75 : List Endpoint := [⟨236, true, (2083/15625)⟩, ⟨149, true, (445453/1000000)⟩, ⟨349, true, (123521/250000)⟩, ⟨679, false, (325833/1000000)⟩, ⟨127, true, (101849/250000)⟩, ⟨259, true, (452397/1000000)⟩, ⟨247, false, (293641/1000000)⟩, ⟨249, true, (82121/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 57, [13, 78, 7, 17, 12], ⟨246, true, (222949/1000000)⟩⟩, ⟨.polynomial 7, [9, 72, 8, 73, 65], ⟨247, true, (121123/500000)⟩⟩, ⟨.polynomial 8, [79, 73, 4, 74, 66], ⟨347, true, (163171/1000000)⟩⟩, ⟨.polynomial 11, [63, 4, 83, 80, 41], ⟨14, true, (278049/1000000)⟩⟩, ⟨.polynomial 93, [19, 82, 54, 21, 7], ⟨26, true, (101817/1000000)⟩⟩, ⟨.polynomial 59, [84, 34, 83, 35, 31], ⟨569, true, (28773/100000)⟩⟩, ⟨.polynomial 87, [23, 41, 84, 40, 9], ⟨126, true, (60873/500000)⟩⟩, ⟨.polynomial 90, [27, 42, 82, 36, 26], ⟨369, true, (217023/1000000)⟩⟩]
def state76 : List Endpoint := [⟨369, true, (217023/1000000)⟩, ⟨126, true, (60873/500000)⟩, ⟨569, true, (28773/100000)⟩, ⟨26, true, (101817/1000000)⟩, ⟨14, true, (278049/1000000)⟩, ⟨347, true, (163171/1000000)⟩, ⟨247, true, (121123/500000)⟩, ⟨246, true, (222949/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨369, true, (217023/1000000)⟩, ⟨126, true, (60873/500000)⟩, ⟨569, true, (28773/100000)⟩, ⟨26, true, (101817/1000000)⟩, ⟨14, true, (278049/1000000)⟩, ⟨347, true, (163171/1000000)⟩, ⟨247, true, (121123/500000)⟩, ⟨246, true, (222949/1000000)⟩, ⟨236, true, (2083/15625)⟩, ⟨149, true, (445453/1000000)⟩, ⟨349, true, (123521/250000)⟩, ⟨679, false, (325833/1000000)⟩, ⟨127, true, (101849/250000)⟩, ⟨259, true, (452397/1000000)⟩, ⟨247, false, (293641/1000000)⟩, ⟨249, true, (82121/100000)⟩, ⟨124, true, (561709/1000000)⟩, ⟨245, true, (244047/500000)⟩, ⟨239, true, (210463/500000)⟩, ⟨279, false, (67233/125000)⟩, ⟨237, true, (116133/500000)⟩, ⟨67, true, (114457/1000000)⟩, ⟨279, true, (244927/500000)⟩, ⟨267, true, (119031/1000000)⟩, ⟨469, false, (281699/500000)⟩, ⟨146, false, (105789/250000)⟩, ⟨346, true, (57369/250000)⟩, ⟨47, false, (25363/100000)⟩, ⟨137, false, (16261/31250)⟩, ⟨469, true, (502723/1000000)⟩, ⟨456, true, (365951/1000000)⟩, ⟨134, false, (326709/500000)⟩, ⟨234, true, (155357/1000000)⟩, ⟨169, true, (98227/500000)⟩, ⟨145, true, (173291/500000)⟩, ⟨257, true, (78369/500000)⟩, ⟨29, true, (188463/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 32, 35, 37, 38, 40, 41, 43, 45, 53, 56, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 94, [35, 48, 12, 50, 14], ⟨157, true, (44667/250000)⟩⟩, ⟨.polynomial 14, [13, 48, 23, 49, 15], ⟨179, true, (28417/100000)⟩⟩, ⟨.polynomial 14, [16, 42, 24, 50, 49], ⟨127, false, (599179/1000000)⟩⟩, ⟨.polynomial 14, [17, 43, 25, 51, 15], ⟨479, false, (6839/50000)⟩⟩, ⟨.polynomial 15, [40, 13, 60, 19, 49], ⟨129, true, (95507/500000)⟩⟩, ⟨.polynomial 95, [15, 38, 5, 14, 29], ⟨139, true, (171937/500000)⟩⟩, ⟨.polynomial 67, [15, 64, 0, 63, 16, 44, 37], ⟨69, true, (202483/1000000)⟩⟩, ⟨.polynomial 103, [58, 29, 40, 27, 1, 30, 4], ⟨369, true, (220497/1000000)⟩⟩]
def state77 : List Endpoint := [⟨369, true, (220497/1000000)⟩, ⟨69, true, (202483/1000000)⟩, ⟨139, true, (171937/500000)⟩, ⟨129, true, (95507/500000)⟩, ⟨479, false, (6839/50000)⟩, ⟨127, false, (599179/1000000)⟩, ⟨179, true, (28417/100000)⟩, ⟨157, true, (44667/250000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 104, [58, 26, 60, 23, 13, 21, 27], ⟨345, true, (70403/200000)⟩⟩, ⟨.polynomial 97, [62, 31, 57, 27, 14, 4, 51], ⟨137, true, (64937/200000)⟩⟩, ⟨.polynomial 98, [33, 4, 32, 61, 64, 0, 21], ⟨123, true, (358109/1000000)⟩⟩, ⟨.polynomial 27, [60, 31, 24, 16, 26, 63, 54], ⟨379, true, (62243/250000)⟩⟩, ⟨.polynomial 77, [71, 41, 7, 69, 68, 19, 37], ⟨29, true, (100733/500000)⟩⟩, ⟨.polynomial 78, [50, 42, 7, 70, 69, 39, 59], ⟨146, true, (3849/15625)⟩⟩, ⟨.polynomial 99, [73, 61, 70, 20, 1, 62, 41], ⟨129, true, (196799/1000000)⟩⟩, ⟨.polynomial 100, [47, 14, 31, 67, 4, 65, 46], ⟨257, true, (43349/250000)⟩⟩]
def state78 : List Endpoint := [⟨257, true, (43349/250000)⟩, ⟨129, true, (196799/1000000)⟩, ⟨146, true, (3849/15625)⟩, ⟨29, true, (100733/500000)⟩, ⟨379, true, (62243/250000)⟩, ⟨123, true, (358109/1000000)⟩, ⟨137, true, (64937/200000)⟩, ⟨345, true, (70403/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 89, [33, 49, 65, 17, 29, 2, 58], ⟨156, true, (124731/500000)⟩⟩, ⟨.polynomial 105, [8, 50, 51, 9, 70, 19, 41], ⟨135, true, (240889/500000)⟩⟩, ⟨.polynomial 106, [21, 39, 41], ⟨27, true, (67061/200000)⟩⟩, ⟨.polynomial 33, [27, 73, 11], ⟨239, true, (446809/1000000)⟩⟩, ⟨.polynomial 34, [26, 4, 70], ⟨245, true, (254321/500000)⟩⟩, ⟨.polynomial 82, [28, 22, 7], ⟨124, true, (591031/1000000)⟩⟩, ⟨.polynomial 107, [29, 64, 76], ⟨469, false, (280273/500000)⟩⟩, ⟨.polynomial 35, [29, 45, 70], ⟨249, true, (8251/10000)⟩⟩]
def state79 : List Endpoint := [⟨249, true, (8251/10000)⟩, ⟨469, false, (280273/500000)⟩, ⟨124, true, (591031/1000000)⟩, ⟨245, true, (254321/500000)⟩, ⟨239, true, (446809/1000000)⟩, ⟨27, true, (67061/200000)⟩, ⟨135, true, (240889/500000)⟩, ⟨156, true, (124731/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨249, true, (8251/10000)⟩, ⟨469, false, (280273/500000)⟩, ⟨124, true, (591031/1000000)⟩, ⟨245, true, (254321/500000)⟩, ⟨239, true, (446809/1000000)⟩, ⟨27, true, (67061/200000)⟩, ⟨135, true, (240889/500000)⟩, ⟨156, true, (124731/500000)⟩, ⟨257, true, (43349/250000)⟩, ⟨129, true, (196799/1000000)⟩, ⟨146, true, (3849/15625)⟩, ⟨29, true, (100733/500000)⟩, ⟨379, true, (62243/250000)⟩, ⟨123, true, (358109/1000000)⟩, ⟨345, true, (70403/200000)⟩, ⟨369, true, (220497/1000000)⟩, ⟨69, true, (202483/1000000)⟩, ⟨479, false, (6839/50000)⟩, ⟨179, true, (28417/100000)⟩, ⟨157, true, (44667/250000)⟩, ⟨126, true, (60873/500000)⟩, ⟨569, true, (28773/100000)⟩, ⟨14, true, (278049/1000000)⟩, ⟨347, true, (163171/1000000)⟩, ⟨247, true, (121123/500000)⟩, ⟨246, true, (222949/1000000)⟩, ⟨236, true, (2083/15625)⟩, ⟨247, false, (293641/1000000)⟩, ⟨279, false, (67233/125000)⟩, ⟨237, true, (116133/500000)⟩, ⟨279, true, (244927/500000)⟩, ⟨267, true, (119031/1000000)⟩, ⟨137, false, (16261/31250)⟩, ⟨456, true, (365951/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 23, 25, 26, 28, 29, 30, 31, 32, 38, 43, 44, 46, 47, 52, 54, 62, 63, 64, 65, 66, 68, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 83, [47, 20, 7], ⟨125, true, (29013/62500)⟩⟩, ⟨.polynomial 36, [48, 47, 22], ⟨259, true, (47373/100000)⟩⟩, ⟨.polynomial 39, [25, 14, 42], ⟨349, true, (505143/1000000)⟩⟩, ⟨.polynomial 101, [35, 15, 39], ⟨139, false, (616291/1000000)⟩⟩, ⟨.polynomial 40, [46, 45, 23], ⟨145, true, (91167/250000)⟩⟩, ⟨.polynomial 108, [38, 6, 26], ⟨459, true, (18627/200000)⟩⟩, ⟨.polynomial 41, [47, 46, 24], ⟨149, true, (47017/100000)⟩⟩, ⟨.polynomial 84, [0, 8], ⟨169, true, (212543/1000000)⟩⟩]
def state80 : List Endpoint := [⟨169, true, (212543/1000000)⟩, ⟨149, true, (47017/100000)⟩, ⟨459, true, (18627/200000)⟩, ⟨145, true, (91167/250000)⟩, ⟨139, false, (616291/1000000)⟩, ⟨349, true, (505143/1000000)⟩, ⟨259, true, (47373/100000)⟩, ⟨125, true, (29013/62500)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 71, [37, 35], ⟨234, true, (41399/250000)⟩⟩, ⟨.polynomial 92, [23], ⟨135, false, (129597/200000)⟩⟩, ⟨.polynomial 92, [16], ⟨345, false, (259111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 54, 31, 37, 14, 25, 6], ⟨456, true, (376641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 55, 32, 38, 12, 9, 5], ⟨469, true, (105327/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 56, 33, 39, 43, 25, 31], ⟨679, true, (36253/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [52, 1, 60, 39, 52], ⟨246, false, (12843/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [53, 2, 61, 40, 13, 9], ⟨569, true, (294519/1000000)⟩⟩]
def state81 : List Endpoint := [⟨569, true, (294519/1000000)⟩, ⟨246, false, (12843/50000)⟩, ⟨679, true, (36253/125000)⟩, ⟨469, true, (105327/200000)⟩, ⟨456, true, (376641/1000000)⟩, ⟨345, false, (259111/500000)⟩, ⟨135, false, (129597/200000)⟩, ⟨234, true, (41399/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [44, 2, 62, 47, 21, 27], ⟨26, true, (102561/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [45, 3, 63, 48, 46, 21], ⟨236, true, (869/6250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [46, 4, 64, 49, 42, 18], ⟨246, true, (224483/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [47, 5, 65, 50, 57, 36], ⟨469, false, (554623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [9, 62, 64, 43, 33, 22, 19], ⟨127, true, (108329/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 63, 65, 44, 3, 2, 68], ⟨267, true, (62429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 64, 66, 45, 26, 22, 20], ⟨279, true, (523173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 65, 67, 46, 38, 10, 7], ⟨679, true, (298743/1000000)⟩⟩]
def state82 : List Endpoint := [⟨679, true, (298743/1000000)⟩, ⟨279, true, (523173/1000000)⟩, ⟨267, true, (62429/500000)⟩, ⟨127, true, (108329/250000)⟩, ⟨469, false, (554623/1000000)⟩, ⟨246, true, (224483/1000000)⟩, ⟨236, true, (869/6250)⟩, ⟨26, true, (102561/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨679, true, (298743/1000000)⟩, ⟨279, true, (523173/1000000)⟩, ⟨267, true, (62429/500000)⟩, ⟨127, true, (108329/250000)⟩, ⟨469, false, (554623/1000000)⟩, ⟨26, true, (102561/1000000)⟩, ⟨246, false, (12843/50000)⟩, ⟨469, true, (105327/200000)⟩, ⟨456, true, (376641/1000000)⟩, ⟨135, false, (129597/200000)⟩, ⟨234, true, (41399/250000)⟩, ⟨169, true, (212543/1000000)⟩, ⟨149, true, (47017/100000)⟩, ⟨139, false, (616291/1000000)⟩, ⟨349, true, (505143/1000000)⟩, ⟨249, true, (8251/10000)⟩, ⟨124, true, (591031/1000000)⟩, ⟨257, true, (43349/250000)⟩, ⟨129, true, (196799/1000000)⟩, ⟨146, true, (3849/15625)⟩, ⟨379, true, (62243/250000)⟩, ⟨69, true, (202483/1000000)⟩, ⟨179, true, (28417/100000)⟩, ⟨126, true, (60873/500000)⟩, ⟨14, true, (278049/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 7, 9, 11, 12, 14, 15, 16, 17, 20, 21, 24, 26, 32, 33, 34, 36, 40, 42, 44, 46, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [28, 22, 30, 31, 38, 25, 21], ⟨67, true, (116769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [29, 23, 31, 32, 17, 16], ⟨247, true, (3876/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [30, 24, 32, 33, 31, 20], ⟨279, false, (534949/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [31, 25, 33, 34, 37, 17], ⟨347, true, (165109/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [32, 26, 34, 35, 23, 11], ⟨467, true, (135401/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 5, 35, 0, 29, 30, 42], ⟨17, true, (197069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, false⟩, [10, 6, 36, 1, 12, 41], ⟨267, false, (64189/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 1,9, true⟩, [11, 7, 37, 2, 19, 18], ⟨179, true, (72223/250000)⟩⟩]
def state83 : List Endpoint := [⟨179, true, (72223/250000)⟩, ⟨267, false, (64189/500000)⟩, ⟨17, true, (197069/1000000)⟩, ⟨467, true, (135401/1000000)⟩, ⟨347, true, (165109/1000000)⟩, ⟨279, false, (534949/1000000)⟩, ⟨247, true, (3876/15625)⟩, ⟨67, true, (116769/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 47, [13, 7, 10], ⟨27, true, (86047/250000)⟩⟩, ⟨.polynomial 65, [7, 10, 39], ⟨249, true, (864237/1000000)⟩⟩, ⟨.polynomial 65, [39, 11, 40], ⟨247, false, (130161/500000)⟩⟩, ⟨.polynomial 75, [8, 13, 46], ⟨679, false, (317091/1000000)⟩⟩, ⟨.polynomial 55, [8, 32, 42], ⟨349, true, (507081/1000000)⟩⟩, ⟨.polynomial 1, [44, 43, 5], ⟨149, true, (118723/250000)⟩⟩, ⟨.polynomial 57, [12, 49, 4, 16, 11], ⟨246, true, (244839/1000000)⟩⟩, ⟨.polynomial 109, [51, 18, 32, 38, 8], ⟨125, true, (239171/500000)⟩⟩]
def state84 : List Endpoint := [⟨125, true, (239171/500000)⟩, ⟨246, true, (244839/1000000)⟩, ⟨149, true, (118723/250000)⟩, ⟨349, true, (507081/1000000)⟩, ⟨679, false, (317091/1000000)⟩, ⟨247, false, (130161/500000)⟩, ⟨249, true, (864237/1000000)⟩, ⟨27, true, (86047/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 110, [26, 11, 1, 12, 5], ⟨346, true, (12071/50000)⟩⟩, ⟨.polynomial 111, [2, 3, 7, 36, 21], ⟨124, true, (148373/250000)⟩⟩, ⟨.polynomial 7, [0, 48, 8, 49, 46], ⟨247, true, (255351/1000000)⟩⟩, ⟨.polynomial 7, [1, 49, 9, 50, 8], ⟨149, true, (520773/1000000)⟩⟩, ⟨.polynomial 7, [9, 48, 10, 51, 50], ⟨124, false, (155467/250000)⟩⟩, ⟨.polynomial 7, [10, 49, 3, 51, 11], ⟨147, false, (48027/500000)⟩⟩, ⟨.polynomial 112, [7, 52, 12, 17, 11], ⟨469, true, (536983/1000000)⟩⟩, ⟨.polynomial 112, [12, 27, 8, 53, 13], ⟨467, false, (28143/200000)⟩⟩]
def state85 : List Endpoint := [⟨467, false, (28143/200000)⟩, ⟨469, true, (536983/1000000)⟩, ⟨147, false, (48027/500000)⟩, ⟨124, false, (155467/250000)⟩, ⟨149, true, (520773/1000000)⟩, ⟨247, true, (255351/1000000)⟩, ⟨124, true, (148373/250000)⟩, ⟨346, true, (12071/50000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 113, [7, 4, 11, 43, 28], ⟨134, true, (90381/200000)⟩⟩, ⟨.polynomial 114, [33, 56, 57, 44, 1], ⟨145, true, (411731/1000000)⟩⟩, ⟨.polynomial 115, [45, 56, 57, 3, 54], ⟨467, true, (68607/500000)⟩⟩, ⟨.polynomial 115, [55, 3, 58, 4, 57], ⟨146, false, (3329/12500)⟩⟩, ⟨.polynomial 13, [10, 61, 51, 3, 0], ⟨123, true, (206917/500000)⟩⟩, ⟨.polynomial 116, [8, 42, 0, 9, 4], ⟨129, false, (18559/50000)⟩⟩, ⟨.polynomial 117, [14, 49, 53, 4, 9], ⟨156, true, (33761/125000)⟩⟩, ⟨.polynomial 118, [10, 58, 1, 9, 11], ⟨127, false, (48033/100000)⟩⟩]
def state86 : List Endpoint := [⟨127, false, (48033/100000)⟩, ⟨156, true, (33761/125000)⟩, ⟨129, false, (18559/50000)⟩, ⟨123, true, (206917/500000)⟩, ⟨146, false, (3329/12500)⟩, ⟨467, true, (68607/500000)⟩, ⟨145, true, (411731/1000000)⟩, ⟨134, true, (90381/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨127, false, (48033/100000)⟩, ⟨156, true, (33761/125000)⟩, ⟨146, false, (3329/12500)⟩, ⟨467, true, (68607/500000)⟩, ⟨145, true, (411731/1000000)⟩, ⟨134, true, (90381/200000)⟩, ⟨467, false, (28143/200000)⟩, ⟨469, true, (536983/1000000)⟩, ⟨247, true, (255351/1000000)⟩, ⟨679, false, (317091/1000000)⟩, ⟨247, false, (130161/500000)⟩, ⟨27, true, (86047/250000)⟩, ⟨17, true, (197069/1000000)⟩, ⟨679, true, (298743/1000000)⟩, ⟨279, true, (523173/1000000)⟩, ⟨267, true, (62429/500000)⟩, ⟨469, false, (554623/1000000)⟩, ⟨246, false, (12843/50000)⟩, ⟨456, true, (376641/1000000)⟩, ⟨135, false, (129597/200000)⟩, ⟨169, true, (212543/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨79, false, (528987/1000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 4, 5, 6, 7, 8, 9, 13, 20, 21, 23, 26, 32, 33, 34, 36, 38, 40, 41, 43, 57, 58, 62, 63, 65, 67, 68, 70] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 119, [5, 1, 25, 4, 19], ⟨146, true, (247451/1000000)⟩⟩, ⟨.polynomial 119, [20, 3, 26, 5, 6], ⟨156, false, (297143/1000000)⟩⟩, ⟨.polynomial 120, [30, 22, 23, 9, 4], ⟨69, true, (157291/500000)⟩⟩, ⟨.polynomial 121, [31, 16, 0, 6, 19], ⟨67, true, (127921/1000000)⟩⟩, ⟨.polynomial 122, [21, 2, 31, 3, 22], ⟨126, false, (17693/125000)⟩⟩, ⟨.polynomial 87, [0, 14, 20, 25, 31], ⟨167, false, (39451/200000)⟩⟩, ⟨.polynomial 123, [17, 30, 18, 14, 6], ⟨47, true, (34281/200000)⟩⟩, ⟨.polynomial 124, [0, 22, 3, 15, 13], ⟨27, true, (384223/1000000)⟩⟩]
def state87 : List Endpoint := [⟨27, true, (384223/1000000)⟩, ⟨47, true, (34281/200000)⟩, ⟨167, false, (39451/200000)⟩, ⟨126, false, (17693/125000)⟩, ⟨67, true, (127921/1000000)⟩, ⟨69, true, (157291/500000)⟩, ⟨156, false, (297143/1000000)⟩, ⟨146, true, (247451/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 125, [30, 18, 0, 31, 22], ⟨47, false, (38983/200000)⟩⟩, ⟨.polynomial 126, [21, 12, 5, 33, 3], ⟨47, true, (39479/200000)⟩⟩]
def state88 : List Endpoint := [⟨47, true, (39479/200000)⟩, ⟨47, false, (38983/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  exact false_of_endpoints (index := areaIndex (0,4,7))
    (l := 0) (u := 1) (low := (39479/200000)) (high := (38983/200000))
    hstate88 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpmm
